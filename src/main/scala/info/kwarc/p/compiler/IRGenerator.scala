package info.kwarc.p.compiler

import info.kwarc.p.{Plus, _}
import info.kwarc.p.compiler.Condition._
import info.kwarc.p.compiler.IRGenerator.TOP_LEVEL_STRUCT_NAME
import info.kwarc.p.compiler.Operation._

import scala.collection.mutable

object IRGenerator {
  private val TOP_LEVEL_STRUCT_NAME = "__top_level"
  private val IGNORED_DECLARATION: ExprDecl => Boolean = d => d.tp match { case _: ProofType => true case _ => false }

  def run(p: Program): IrProgram = {
    val ig = new IRGenerator()

    val gc = GlobalContext(p.voc)
    ig.compileModule(Module("", closed = false, p.voc))(gc)
    if (p.main != Unit.Value) {
      ig.compileMain(p.main)(gc)
    }

    IrProgram(ig.declaredFunctions, ig.structs.toList, ig.globals.toList, ig.functions.toList)
  }
}

case class Variable(name: String, irVar: IrVar, mutable: Boolean)

case class RegionalEnvironment(region: Option[IrVar] = None, local: LocalEnvironment = LocalEnvironment.empty, parent: Option[RegionalEnvironment] = None) {
  def allocate(n: String, vl: IrVar, mutable: Boolean = true): Unit = {
    if (!vl.tp.isInstanceOf[IrPtrType] && mutable) throw new RuntimeException(s"Mutable variable $n is not a pointer")
    local.fields ::= Variable(n, vl, mutable)
  }

  def inNewBlock[A](a: => A): A = {
    val prevFields = local.fields
    try {a}
    finally {
      local.fields = prevFields
    }
  }
}

case class LocalEnvironment(var fields: List[Variable]) {
  def getO(n: String) = fields.find(_.name == n)
}

object LocalEnvironment {
  def empty = LocalEnvironment(Nil)
}

object SpecialFunctions {
  val malloc = IrDeclFun("malloc", IrFunType(IrPtrType(IrIntType.I64), List(IrIntType.I64)))

  val theoryCreate = IrDeclFun("theory_create", IrFunType(IrPtrType(), List(IrIntType.I64, IrPtrType())))
  val theoryFinalize = IrDeclFun("theory_finalize", IrFunType(IrVoidType, List(IrPtrType(), IrPtrType())))
  val theoryInitField = IrDeclFun("theory_init_field", IrFunType(IrVoidType, List(IrPtrType(), IrPtrType(), IrPtrType())))
  val theoryGetField = IrDeclFun("theory_get_field", IrFunType(IrPtrType(), List(IrPtrType(), IrPtrType())))
  val matchFailure = IrDeclFun("match_failure", IrFunType(IrVoidType, Nil))

  val stringInit = IrDeclFun("string_init", IrFunType(IrPtrType(), List(IrPtrType())))
  val stringCStr = IrDeclFun("string_c_str", IrFunType(IrPtrType(), List(IrPtrType())))
  val stringCompare = IrDeclFun("string_compare", IrFunType(IrIntType.I1, List(IrPtrType(), IrPtrType())))

  val stdin = IrGlobalExtern("stdin", IrPtrType(null))
}

object SpecialStructs {
  // {fun_ptr, env_ptr}
  val lambda = IrStruct("lambda", List(IrFunType(IrPtrType(), List(IrPtrType())), IrPtrType()))
}

private object TypeExpansion extends StatelessTraverser {
  override def apply(tp: Type)(implicit gc: GlobalContext, a: Unit): Type = tp match {
    case MaybeAppliedRef(r, tpArgs, expArgs) =>
      gc.lookupRef(r) match {
        case Some(td: TypeDecl) =>
          td.dfO match {
            case Some(df) =>
              val sub = td.params.substitute(tpArgs ::: expArgs)
              apply(df.substituteInType(sub))
            case None =>
              MaybeAppliedRef(r, tpArgs.map(apply), expArgs)
          }
        case Some(_: TVarDecl) if tpArgs.isEmpty && expArgs.isEmpty => r
        case _ => applyDefault(tp)
      }

    case ct: ClassType => ct
    case _ => applyDefault(tp)
  }
}

// Collects all closed refs of the current region that an expression evaluates directly.
// It does not enter lambdas (evaluated later) or subexpressions that live in another region.
// TODO traverse into ExprOver
private object ClosedRefCollector {
  def apply(gc: GlobalContext, exp: Expression): List[String] = {
    val found = mutable.LinkedHashSet[String]()
    val t = new StatelessTraverser {
      override def apply(exp: Expression)(implicit gc: GlobalContext, a: Unit): Expression = exp match {
        case ClosedRef(n) => found += n; exp
        case OwnedExpr(o, _, _) => apply(o); exp
        case _: Lambda | _: Instance | _: ExprOver => exp
        case _ => applyDefault(exp)
      }
    }
    t(gc, exp)
    found.toList
  }
}


private class IRGenerator {

  private val declaredFunctions: mutable.ArrayBuffer[IrDeclFun] = mutable.ArrayBuffer(
    SpecialFunctions.malloc,
    SpecialFunctions.theoryCreate, SpecialFunctions.theoryFinalize, SpecialFunctions.theoryInitField, SpecialFunctions.theoryGetField,
    SpecialFunctions.matchFailure,
    SpecialFunctions.stringInit, SpecialFunctions.stringCStr, SpecialFunctions.stringCompare
  )

  private val globals: mutable.ArrayBuffer[IrGlobalValue] = mutable.ArrayBuffer(SpecialFunctions.stdin)
  private val structs: mutable.ArrayBuffer[IrStruct] = mutable.ArrayBuffer(SpecialStructs.lambda)
  private val functions: mutable.ArrayBuffer[IrFun] = mutable.ArrayBuffer()

  private val nameCount: mutable.Map[String, Int] = mutable.Map().withDefaultValue(0)
  private val prodStructName: mutable.Map[List[IrType], String] = mutable.Map()
  private val stringGlobals: mutable.Map[String, IrGlobal] = mutable.Map()
  private val closureAdapters = mutable.Map[String, IrFun]()
  private var regions = List(RegionalEnvironment())
  private def frame = regions.head

  private var ctx: FunctionContext = _

  private def lookupLocalO(n: String): Option[Variable] = {
    var reg = regions.headOption
    while (reg.nonEmpty) {
      reg.get.local.getO(n) match {
        case Some(variable) => return Some(variable)
        case None => reg = reg.get.parent
      }
    }
    None
  }

  private def lookupLocal(n: String): Variable = lookupLocalO(n).getOrElse(throw new RuntimeException(s"Variable $n " +
    s"not found"))

  def compileMain(exp: Expression)(implicit gc: GlobalContext): Unit = {
    inNewFunctionCtx {
      val value = compileExpression(exp)(gc)
      ctx.emit(IrReturn(value))

      // We require that the main expression evaluates to a 64-bit integer.
      val mainFun = IrFun("main", IrFunType(IrIntType.I64, Nil), Nil, ctx.buildBlocks())
      functions += mainFun
    }
  }

  /** Compiles an expression
   * All instructions will be inserted into the current block / function context.
   *
   * @param exp Expression to compile
   * @return IrValue representing the result of the expression. */
  private def compileExpression(exp: Expression)(implicit gc: GlobalContext): IrValue = exp match {
    // treated as i64 integers.
    case NumberValue(tp, re, _) =>  tp match {
      case NumberType.Int => IrConst(re.asInstanceOf[Rat].enu.toInt)
      case NumberType.Float => IrConst(re.asInstanceOf[ApproxReal].value)
      case NumberType.Rat=>
        val num = re.asInstanceOf[Rat]
        val initializer = fresh("rational_init")
        val g = IrGlobal(initializer, rationalNumbers.decl, Some(s"{i64 ${num.enu.longValue}, i64 ${num.deno.longValue} }"))
        globals.append(g)
        if (!structs.exists(x => x.name == rationalNumbers.decl.name)){
          //memset
          declaredFunctions.append(IrDeclFun("llvm.memcpy.inline.p0.p0.i64",
            IrFunType(IrVoidType, List(IrPtrType(null), IrPtrType(null), IrIntType.I64, IrIntType.I1))))

          structs.append(rationalNumbers.decl)
          rationalNumbers.functions.foreach(x => functions.append(x._2))
        }
        val rat = IrRational(g, null)
        rat
      }

     // Booleans are represented using i1 integers.
    case BoolValue(value) => IrConst(value)
    case StringValue(value) =>
      val id = stringGlobals.getOrElseUpdate(value, {
        val bytes = value.getBytes("UTF-8").map(x => f"\\${x & 0xFF}%02X").mkString("")
        val v = IrGlobal(fresh("name"), IrConstChar(bytes.count(x => x=='\\')), Some(s"c\"$bytes\\00\""))
        globals.append(v)
        v
      })
      val tmp = IrVar(IrPtrType(), fresh("tmp"))


      ctx.emit(IrCall(Some(tmp), IrFunctionRef(SpecialFunctions.stringInit), List(id)))
      //ctx.emit(IrStore(tmp, va))
      //globals.append(va)
      //tmp
      val glob = IrGlobal(fresh("str"), IrPtrType())
      globals.append(glob)
      ctx.emit(IrStore(tmp, glob))

      glob

    // Unit value is represented as a special constant to make it easy to
    // spot when debugging
    case Unit.Value => IrConst(0xdeadbeef) // note that Unit.Value is defined
    case IfThenElse(cond, thn, elsO) =>
      compileIfThenElse(cond, thn, elsO)
    case While(cond, body) =>
      val bodyB = ctx.newBlock("body")
      val loopB = ctx.newBlock("loop")
      val endB = ctx.newBlock("end")

      ctx.emit(IRBranch(loopB.label))
      ctx.insertBlock(bodyB)
      compileExpression(body)
      ctx.emit(IRBranch(loopB.label))
      ctx.insertBlock(loopB)
      ctx.emit(IrCondBranch(compileExpression(cond), bodyB.label, endB.label))
      ctx.insertBlock(endB)

      compileExpression(Unit.Value)
    case Equality(positive, tp, left, right) =>
      val lO = compileExpression(left)
      val rO = compileExpression(right)
      val cmpResult = IrVar(IrIntType.I1, fresh("cmp_result")) // We only support comparisons of boolean, numbers
      // (approximated as i64) and UnitValue
      assert(lO.tp.isInstanceOf[IrIntType])
      assert(rO.tp.isInstanceOf[IrIntType])

      ctx.emit(IrICmp(cmpResult, if (positive) EQUAL else NOT_EQUAL, lO, rO))
      cmpResult
    case Application(f, args) => f match {
      case bo@BaseOperator(operator, FunType(ins, out)) => operator match {
        case inf: Comparison =>
          val irCond = inf match {
            case Greater => SIGNED_GREATER_THAN
            case GreaterEq => SIGNED_GREATER_EQUAL
            case Less => SIGNED_LESS_THAN
            case LessEq => SIGNED_LESS_EQUAL
            case _ => ???
          }
          val cmpResult = IrVar(IrIntType.I1, fresh("cmp_result"))
          ctx.emit(IrICmp(cmpResult, irCond, compileExpression(args(0)), compileExpression(args(1))))
          cmpResult
        case inf: InfixOperator => val numArgs = args.length
          if (numArgs == 0) {
            compileExpression(inf.neutral.get)
          } else if (numArgs == 1) {
            compileExpression(args(0))
          } else {

            val (left, right) = if (numArgs > 2) {
              if (inf.assoc == RightAssociative) {
                (compileExpression(args(0)), compileExpression(Application(bo, args.tail)))
              } else {
                (compileExpression(Application(bo, args.init)), compileExpression(args.last))
              }
            } else {
              (compileExpression(args(0)), compileExpression(args(1)))
            }

            var op_result: IrVar = null
            //rational numbers
            if (inf == Divide){
              var rat: IrValue = null
              bo.tp match {
                case FunType(_, NumberType.Rat) =>{

                  (left, right) match {
                    case (l: IrConst, r: IrConst) => {// rhs values (constants) -> memset through global
                      val initializer = fresh("rational_init")

                      val g = IrGlobal(initializer, rationalNumbers.decl, Some(s"{i64 ${l.value}, i64 ${r.value} }"))
                      val ptr = IrVar(rationalNumbers.decl, fresh("rat"))
                      ctx.emit(IrAlloca(ptr))
                      ctx.emit(IrCall(None,IrFunctionRef(rationalNumbers.memSetFunc), List(IrVar(IrPtrType(null), ptr.name), g, IrConst(16), IrConst(false))))
                      globals.append(g)
                      rat = IrRational(g, ptr)
                    }
                    case _ => //lhs value use store operations instead
                      val trgNum = IrVar(IrPtrType(null), fresh("num"))
                      val label = fresh("rat")
                      val decl = IrVar(rationalNumbers.decl, label)
                      val ptr = IrVar(IrPtrType(null), label)
                      ctx.emit(IrAlloca(decl))
                      ctx.emit(IrGetElement(trgNum, rationalNumbers.decl, ptr, List(0,0)))
                      left match {
                        case c: IrConst =>
                          ctx.emit(IrStore(c, trgNum))
                        case v: IrVar =>
                          ctx.emit(IrStore(v, trgNum))
                      }
                      val trgDeno = IrVar(IrPtrType(null), fresh("deno"))
                      ctx.emit(IrGetElement(trgDeno, rationalNumbers.decl, ptr, List(0,1)))
                      right match {
                        case c: IrConst =>
                          ctx.emit(IrStore(c, trgDeno))
                        case v: IrVar =>
                          ctx.emit(IrStore(v, trgDeno))
                      }
                      rat = IrRational(null, ptr)
                    }

                  if (!structs.exists(x => x.name == rationalNumbers.decl.name)){
                    //memset
                    declaredFunctions.append(rationalNumbers.memSetFunc)

                    structs.append(rationalNumbers.decl)
                    rationalNumbers.functions.foreach(x => functions.append(x._2))
                  }
                }
              }
              return rat
            }

            def emitFloatOp(l: IrValue, r: IrValue): Unit = {
              val irOp = inf match {
                case Plus => FADD
                case Minus => FSUB
                case Times => FMUL
                case Divide => FDIV
              }
              ctx.emit(IrBinOp(op_result, irOp, l, r))
            }

            def emitRatOp(l: IrValue, r: IrValue): Unit = {
              op_result = IrVar(IrStructTyped("", List(IrIntType.I64, IrIntType.I64)), fresh("op_result"))
              val ptrLeft = IrVar(IrPtrType(null), l.asInstanceOf[IrRational].v.name)
              val ptrRight = IrVar(IrPtrType(null), r.asInstanceOf[IrRational].v.name)
              inf match {
                case Plus =>
                  ctx.emit(IrCall(Some(op_result), IrFunctionRef(rationalNumbers.add()._2), List(ptrLeft, ptrRight)))
                case Minus =>
                  val op_temp = IrVar(IrStructTyped("", List(IrIntType.I64, IrIntType.I64)), fresh("op_tmp"))
                  ctx.emit(IrCall(Some(op_temp), IrFunctionRef(rationalNumbers.negate()._2), List(ptrRight)))
                  ctx.emit(IrCall(Some(op_result), IrFunctionRef(rationalNumbers.add()._2), List(ptrLeft,op_temp)))
                case Times =>
                  ctx.emit(IrCall(Some(op_result), IrFunctionRef(rationalNumbers.mul()._2), List(ptrLeft,ptrRight)))
                case Divide =>
                  val op_temp = IrVar(IrStructTyped("", List(IrIntType.I64, IrIntType.I64)), fresh("op_tmp"))
                  ctx.emit(IrCall(Some(op_temp), IrFunctionRef(rationalNumbers.invert()._2), List(ptrLeft,ptrRight)))
                  ctx.emit(IrCall(Some(op_result), IrFunctionRef(rationalNumbers.mul()._2), List(ptrLeft,op_temp)))
              }
            }



            (ins.variables(0).tp, ins.variables(1).tp) match {
              case (NumberType.Rat, NumberType.Rat) =>
               emitRatOp(left, right)

              case (NumberType.Rat, NumberType.Int) =>
                val denoNew = IrVar(IrPtrType(IrIntType.I64), fresh("deno"))
                val struct = IrVar(rationalNumbers.decl, fresh("conv"))
                val numPtr = IrVar(IrPtrType(IrIntType.I64), fresh("numPtr"))
                val denoPtr = IrVar(IrPtrType(IrIntType.I64), fresh("deno"))

                ctx.emit(IrAlloca(struct))
                ctx.emit(IrAlloca(IrVar(IrIntType.I64, denoNew.name)))
                val numNew = left
                ctx.emit(IrGetElement(numPtr, IrIntType.I8, IrVar(IrPtrType(null), struct.name), List(0)))
                ctx.emit(IrStore(numNew, numPtr))

                ctx.emit(IrStore(IrConst(1L), denoNew))
                ctx.emit(IrGetElement(denoPtr, IrIntType.I8, IrVar(IrPtrType(null), struct.name), List(8)))
                ctx.emit(IrStore(denoNew, denoPtr))

                emitRatOp(IrRational(null, struct), right)
              case (NumberType.Int, NumberType.Rat) =>
                val denoNew = IrVar(IrPtrType(IrIntType.I64), fresh("deno"))
                val struct = IrVar(rationalNumbers.decl, fresh("conv"))
                val numPtr = IrVar(IrPtrType(IrIntType.I64), fresh("numPtr"))
                val denoPtr = IrVar(IrPtrType(IrIntType.I64), fresh("deno"))

                ctx.emit(IrAlloca(struct))
                ctx.emit(IrAlloca(IrVar(IrIntType.I64, denoNew.name)))
                val numNew = right
                ctx.emit(IrGetElement(numPtr, IrIntType.I8, IrVar(IrPtrType(null), struct.name), List(0)))
                ctx.emit(IrStore(numNew, numPtr))

                ctx.emit(IrStore(IrConst(1L), denoNew))
                ctx.emit(IrGetElement(denoPtr, IrIntType.I8, IrVar(IrPtrType(null), struct.name), List(8)))
                ctx.emit(IrStore(denoNew, denoPtr))
                emitRatOp(left, IrRational(null, struct))

              case (NumberType.Float, NumberType.Float) =>
                op_result = IrVar(IrFloat64(), fresh("op_result"))
                emitFloatOp(left, right)
              case (NumberType.Float, NumberType.Int) =>
                val conv = IrVar(IrFloat64(), fresh("conv"))
                ctx.emit(IrConvert(left, conv))
                op_result = IrVar(IrFloat64(), fresh("op_result"))
                emitFloatOp(conv, right)
              case (NumberType.Int, NumberType.Float) =>
                val conv = IrVar(IrFloat64(), fresh("conv"))
                ctx.emit(IrConvert(right, conv))
                op_result = IrVar(IrFloat64(), fresh("op_result"))
                emitFloatOp(left, conv)
              case (StringType, StringType) =>
                val builtin = loadBuiltin("str_append")
                op_result = IrVar(IrPtrType(null), "res")
                //TODO fix segFault
                ctx.emit(IrCall(Some(op_result), IrFunctionRef(builtin), List[IrValue](left, right)))

              case _ =>
                val irOp = inf match {
                  case Plus => IADD
                  case Minus => ISUB
                  case Times => IMUL
                  case Divide => IDIV
                }
                op_result = IrVar(IrIntType.I64, fresh("op_result"))
                ctx.emit(IrBinOp(op_result, irOp, left, right))
            }

            op_result
          }
      }
      case r => applyLambda(compileExpression(r), args.map(compileExpression))
    }
    case o: OpenRef => loadOpenRef(o)
    case r: ClosedRef => loadClosedRef(r)
    case OwnedExpr(own, dom, e) =>
      val instPtr = compileExpression(own)
      val re = RegionalEnvironment(Some(instPtr.asInstanceOf[IrVar]))
      inFrame(re) {
        compileExpression(e)(gc.push(dom, Some(own)))
      }
    case o: VarRef => loadVarRef(o)
    case Lambda(ins, body, _) =>
      val params = ins.variables.reverse.map(v => v.name -> IrVar(llvmType(v.tp), v.name))
      // TODO proper traverser, that also collects ClosedRef and This usage for regions
      val env = captureEnvironment(FreeVariables.collect(gc, exp, infer = true))
      val envPtr = writeFunctionEnvironment(env)

      val lambdaFun = compileClosureFunction("lambda", env, params) {
        compileExpression(body)(gc.append(ins))
      }

      val structPtr = mallocStruct(SpecialStructs.lambda)
      storeField(SpecialStructs.lambda, structPtr, IrFunctionRef(lambdaFun), 0)
      storeField(SpecialStructs.lambda, structPtr, envPtr, 1)
      structPtr
    case Block(exprs) =>
      frame.inNewBlock {
        var gcI = gc
        val result = if (exprs.nonEmpty) {
          exprs.dropRight(1).foreach { e =>
            compileExpression(e)(gcI)
            gcI = gcI.append(LocalContext.collectContext(e))
          }
          compileExpression(exprs.last)(gcI)
        } else {
          // dummy value (Unit.Value)
          compileExpression(Unit.Value)
        }
        result
      }
    case Return(exp, false) =>
      val value = compileExpression(exp)
      ctx.emit(value.tp match {
        case IrVoidType => IrReturnVoid
        case _ => IrReturn(value)
      })
      compileExpression(Unit.Value)
    case e@EVarDecl(_, _, dfO, _, _) => bindDeclaration(e, dfO.map(compileExpression))
    case Assign(target, value) =>
      compileAssignment(target, compileExpression(value))
      compileExpression(Unit.Value)
    // TODO case inst: Instance if inst.isRuntime =>
    case Instance(concreteTheory) =>
      val gcI = gc.enter(concreteTheory)

      val fields = instanceFields(concreteTheory)
      val names = fields.map(f => compileExpression(StringValue(f.name)))

      val namesInit = names.map(_.renderWithType()).mkString("[", ", ", "]")

      val namesArray = IrGlobal(
        fresh("field_names"),
        IrArrayType(names.length, IrPtrType()),
        Some(namesInit)
      )
      globals += namesArray

      val theoryPtr = IrVar(
        IrPtrType(),
        fresh("theory")
      )

      ctx.emit(IrCall(
        Some(theoryPtr),
        IrFunctionRef(SpecialFunctions.theoryCreate),
        List(IrConst(fields.length.toLong), namesArray)
      ))

      // Registers a lazy initializer for every field. All initializers share one environment, stored in the instance,
      // that captures the free local variables of the field definitions and the regions
      val re = RegionalEnvironment(Some(theoryPtr), parent = Some(frame))
      inFrame(re) {
        val freeVariables = fields.flatMap(f => FreeVariables.collect(gcI, f.dfO.get, infer = true)).distinct
        val env = captureEnvironment(freeVariables)
        val envPtr = writeFunctionEnvironment(env)

        fields.foreach { field =>
          val initFun = compileClosureFunction(s"init_${field.name}", env, Nil) {
            val result = compileExpression(field.dfO.get)(gcI)
            boxValue(result, fresh(s"value_ptr_${field.name}"))
          }

          ctx.emit(IrCall(
            None,
            IrFunctionRef(SpecialFunctions.theoryInitField),
            List(theoryPtr, compileExpression(StringValue(field.name)), IrFunctionRef(initFun))
          ))
        }
        // theory_finalize makes sure all values are initialized by accessing their lazy set values
        ctx.emit(IrCall(None, IrFunctionRef(SpecialFunctions.theoryFinalize), List(theoryPtr, envPtr)))
      }
      theoryPtr
    case This(lev) =>
      var r = frame
      var l = lev
      while (l>1) {
        r = r.parent.getOrElse(throw new IllegalArgumentException("no parent"))
        l -= 1
      }
      r.region.getOrElse(throw new IllegalArgumentException("no owner"))
    case Tuple(comps) =>
      val values = comps.map(compileExpression)
      // Tuples are immutable, so they are struct values
      buildStruct(findProdStruct(values.map(a => a.tp)), values)
    case Projection(tuple, index) =>
      val value = compileExpression(tuple)
      // Projection indices start at 1, but llvm struct fields are 0 indexed
      extractField(tupleStruct(value), value, index - 1)
    case Match(e, cases, false) =>
      val target = compileExpression(e)
      val endB = ctx.newBlock("end")
      // result of a case, label of the block that jumps to endB with it
      val incoming = mutable.ListBuffer[(IrValue, String)]()

      cases.foreach { case MatchCase(context, pattern, body) =>
        frame.inNewBlock {
          val gcI = gc.append(context)
          // Pattern variables, which will be assigned in compileMatch
          context.decls.foreach { case vd: EVarDecl => bindDeclaration(vd, None)(gcI) }
          val bindings = context.decls.collect { case vd: EVarDecl => vd.name }.toSet

          val nextMatchB = ctx.newBlock("next_match")
          val matchedB = ctx.newBlock("matched")
          ctx.emit(IrCondBranch(compileMatch(pattern, target, bindings)(gcI), matchedB.label, nextMatchB.label))
          ctx.insertBlock(matchedB)

          incoming ++= branchTo(endB, compileExpression(body)(gcI))
          ctx.insertBlock(nextMatchB)
        }
      }

      // No case applied: fail at runtime like the interpreter does.
      ctx.emit(IrCall(None, IrFunctionRef(SpecialFunctions.matchFailure), Nil))
      ctx.emit(IrUnreachable)

      ctx.insertBlock(endB)
      mergeResults(incoming.toList)
  }

  // Ends the current block of a branch by jumping to `end` with the branch's value.
  // Returns the phi entry, or None if the branch already left the block (e.g. through `return`).
  private def branchTo(end: BlockBuilder, value: IrValue): Option[(IrValue, String)] = {
    if (ctx.isTerminated) None
    else {
      val entry = value -> ctx.currentLabel
      ctx.emit(IRBranch(end.label))
      Some(entry)
    }
  }

  // Emits a phi node at the start of the current block that joins the results of its predecessor blocks.
  private def mergeResults(incoming: List[(IrValue, String)])(implicit gc: GlobalContext): IrValue = {
    if (incoming.isEmpty) {
      compileExpression(Unit.Value)
    } else {
      val tp = incoming.head._1.tp
      val result = IrVar(tp, fresh("result"))
      ctx.emit(IrPhi(result, incoming))
      result
    }
  }

  private case class ClosureEnvironment(captured: List[(String, Variable)], regions: List[Option[IrVar]])

  // Captures the current environment, so it can be stored and then read back and used later, in a different context
  private def captureEnvironment(freeVariables: List[String]): ClosureEnvironment = {
    val captured = freeVariables.map { n => n -> lookupLocal(n) }
    val regions = Iterator.iterate(Option(frame))(_.flatMap(_.parent)).takeWhile(_.isDefined).map(_.get.region).toList
    ClosureEnvironment(captured, regions)
  }

  // Allocates environment (captured variables and all parent regions) on the heap.
  private def writeFunctionEnvironment(env: ClosureEnvironment): IrVar = {
    val ClosureEnvironment(captured, regions) = env
    val ptrSize = IrVar(IrIntType.I64, fresh("ptrSize"))
    ctx.emit(IrComputeSize(ptrSize, IrPtrType()))
    val envPtr = IrVar(IrPtrType(), fresh("env_ptr"))
    val envSize = IrVar(IrIntType.I64, fresh("env_size"))

    ctx.emit(IrBinOp(envSize, IMUL, ptrSize, IrConst(captured.length + regions.length)))
    ctx.emit(IrCall(Some(envPtr), IrFunctionRef(SpecialFunctions.malloc), List(envSize)))

    captured.zipWithIndex.foreach { case ((_, variable), i) =>
      val fieldPtr = IrVar(IrPtrType(variable.irVar.tp), fresh(s"env_field${i}_ptr"))
      ctx.emit(IrGetElement(fieldPtr, IrPtrType(), envPtr, List(i)))
      ctx.emit(IrStore(variable.irVar, fieldPtr))
    }

    regions.zipWithIndex.foreach { case (region, i) =>
      val regionPtr = IrVar(IrPtrType(), fresh("region_ptr"))
      ctx.emit(IrGetElement(regionPtr, IrPtrType(), envPtr, List(captured.length + i)))
      ctx.emit(IrStore(region.getOrElse(IrNullValue), regionPtr))
    }
    envPtr
  }

  // Reads the environment pointer and rebuilds the frames of the closure.
  private def readFunctionEnvironment(envPtrArg: IrVar, env: ClosureEnvironment, params: List[(String, IrVar)]): RegionalEnvironment = {
    val ClosureEnvironment(captured, regions) = env
    // regions are innermost first, so build the parent chain starting from the outermost one
    val re = regions.zipWithIndex.reverse.foldLeft(Option.empty[RegionalEnvironment]) { case (parent, (regionO, i)) =>
      val region = regionO.map { _ =>
        val regionPtr = IrVar(IrPtrType(), fresh("region_ptr"))
        val regionVar = IrVar(IrPtrType(), fresh("region"))
        ctx.emit(IrGetElement(regionPtr, IrPtrType(), envPtrArg, List(captured.length + i)))
        ctx.emit(IrLoad(regionVar, regionPtr))
        regionVar
      }
      Some(RegionalEnvironment(region, parent = parent))
    }.get

    captured.zipWithIndex.foreach { case ((name, variable), i) =>
      val envField = IrVar(variable.irVar.tp, fresh(s"env_field$i"))
      val fieldPtr = IrVar(IrPtrType(variable.irVar.tp), fresh(s"env_field${i}_ptr"))
      ctx.emit(IrGetElement(fieldPtr, IrPtrType(), envPtrArg, List(i)))
      ctx.emit(IrLoad(envField, fieldPtr))
      re.allocate(name, envField, variable.mutable)
    }

    params.foreach { case (name, arg) => re.allocate(name, arg, mutable = false) }
    re
  }

  // Compiles a function, which receives a closure environment as an argument, which is read and used in the function body.
  private def compileClosureFunction(name: String, env: ClosureEnvironment, params: List[(String, IrVar)])(body: => IrValue): IrFun = {
    val fun = inNewFunctionCtx {
      val envPtrArg = IrVar(IrPtrType(), fresh("env_ptr_arg"))
      val re = readFunctionEnvironment(envPtrArg, env, params)
      val result = inFrame(re)(body)
      ctx.emit(IrReturn(result))
      IrFun(fresh(name), IrFunType(result.tp, IrPtrType() :: params.map(_._2.tp)), envPtrArg :: params.map(_._2), ctx.buildBlocks())
    }
    functions += fun
    fun
  }

  private def compileIfThenElse(cond: Expression, thn: Expression, elsO: Option[Expression])(implicit gc: GlobalContext): IrValue = {
    // TODO frame.inNewBlock for then block
    // Based on ideas from
    // https://llvm.org/docs/tutorial/MyFirstLanguageFrontend/LangImpl05.html#if-then-else
    val thenB = ctx.newBlock("then")
    val elseB = elsO.map(_ => ctx.newBlock("else"))
    val endB = ctx.newBlock("end")

    ctx.emit(IrCondBranch(compileDynamicBoolean(cond), thenB.label, elseB.map(_.label).getOrElse(endB.label)))
    val condLabel = ctx.currentLabel

    ctx.insertBlock(thenB)
    val gcT = gc.append(LocalContext.collectContext(cond))
    val thnO = compileExpression(thn)(gcT)
    val thenIncoming = branchTo(endB, thnO)

    val elseIncoming = elseB.zip(elsO) match {
      case Some((block, els)) =>
        ctx.insertBlock(block)
        branchTo(endB, compileExpression(els))
      // Without else the condition jumps straight to `end`; that path has no meaningful value.
      case None => Some(IrPoison(thnO.tp) -> condLabel)
    }

    ctx.insertBlock(endB)
    mergeResults(thenIncoming.toList ++ elseIncoming)
  }

  // Compiler equivalent of Interpreter.interpretDynamicBoolean.
  private def compileDynamicBoolean(exp: Expression)(implicit gc: GlobalContext): IrValue = exp match {
    case Assign(target, value) => compileMatch(target, compileExpression(value))
    case _ => compileExpression(exp)
  }

  private def compileAssignment(target: Expression, value: IrValue)(implicit gc: GlobalContext): Unit = target match {
    case VarRef(name) => storeInVariable(lookupLocal(name), value)
    case vd: EVarDecl => bindDeclaration(vd, Some(value))
    case ClosedRef(n) =>
      frame.region match {
        case Some(theoryHeaderPtr) =>
          val fieldValuePtr = IrVar(IrPtrType(), fresh(s"field_value_ptr"))
          ctx.emit(IrCall(Some(fieldValuePtr), IrFunctionRef(SpecialFunctions.theoryGetField), List(theoryHeaderPtr, compileExpression(StringValue(n)))))
          ctx.emit(IrStore(value, fieldValuePtr))
        case None => throw new IllegalArgumentException("ClosedRef must be in a region")
      }
    case OwnedExpr(own, dom, e) =>
      val instPtr = compileExpression(own)
      val re = RegionalEnvironment(Some(instPtr.asInstanceOf[IrVar]))
      inFrame(re) {
        compileAssignment(e, value)(gc.push(dom, Some(own)))
      }
    case Tuple(components) =>
      val struct = tupleStruct(value)
      components.zipWithIndex.foreach { case (component, index) =>
        compileAssignment(component, extractField(struct, value, index))
      }
    case _ => ???
  }

  // Matches the value of the target expression against the value. Returns true if they match
  // This may bind new variables to the target expression.
  private def compileMatch(target: Expression, value: IrValue, bindings: Set[String] = Set.empty)
    (implicit gc: GlobalContext): IrValue = target match {
    case VarRef(name) if bindings.contains(name) =>
      // n is pattern-variable
      storeInVariable(lookupLocal(name), value)
      IrConst(true)
    case VarRef(name) =>
      val current = loadVarRef(VarRef(name))
      current match {
        case IrVar(IrPtrType(IrConstChar(_)),_) =>//string compare
          val ret = IrVar(IrIntType.I1, fresh("res"))
          ctx.emit(IrCall(Some(ret), new IrFunctionRef(SpecialFunctions.stringCompare), List(current, value)))
          ret
        case _ => compileIntCompare(current, value)
      }

    case vd: EVarDecl =>
      bindDeclaration(vd, Some(value))
      IrConst(true)
    case Tuple(components) =>
      val struct = tupleStruct(value)
      components.zipWithIndex
        .map { case (component, index) => compileMatch(component, extractField(struct, value, index), bindings) }
        .foldLeft[IrValue](IrConst(true))(compileBooleanAnd)
    case nv: NumberValue =>
      val current = compileExpression(nv)
      compileIntCompare(current, value)
    case _ => ???
  }

  private def compileBooleanAnd(left: IrValue, right: IrValue): IrValue = {
    val result = IrVar(IrIntType.I1, fresh("bool_and"))
    ctx.emit(IrBinOp(result, IAND, left, right))
    result
  }

  private def compileIntCompare(left: IrValue, right: IrValue): IrValue = {
    val result = IrVar(IrIntType.I1, fresh("int_compare"))
    ctx.emit(IrICmp(result, EQUAL, left, right))
    result
  }

  // TODO do not malloc immutable variables
  private def bindDeclaration(vd: EVarDecl, value: Option[IrValue])(implicit gc: GlobalContext): IrVar = {
    val size = IrVar(IrIntType.I64, fresh("size"))
    ctx.emit(IrComputeSize(size, llvmType(vd.tp)))

    val ptr = IrVar(IrPtrType(llvmType(vd.tp)), fresh(s"var_${vd.name}"))
    ctx.emit(IrCall(Some(ptr), IrFunctionRef(SpecialFunctions.malloc), List(size)))
    value.foreach(v => ctx.emit(IrStore(v, ptr)))
    frame.allocate(vd.name, ptr)
    ptr
  }

  private def tupleStruct(value: IrValue): IrStruct = value.tp match {
    case struct: IrStruct => struct
    case _ => throw new IllegalArgumentException(s"Expected tuple struct, got ${value.tp}")
  }

  private def buildStruct(struct: IrStruct, fields: List[IrValue]): IrValue = {
    fields.zipWithIndex.foldLeft[IrValue](IrPoison(struct)) { case (agg, (field, index)) =>
      val next = IrVar(struct, fresh(s"${struct.name}_build"))
      ctx.emit(IrInsertValue(next, agg, field, index))
      next
    }
  }

  private def extractField(struct: IrStruct, value: IrValue, fieldIndex: Int): IrVar = {
    val field = IrVar(struct.fields(fieldIndex), fresh(s"${struct.name}_field$fieldIndex"))
    ctx.emit(IrExtractValue(field, value, fieldIndex))
    field
  }

  private def instanceFields(theory: Theory)(implicit gc: GlobalContext): List[ExprDecl] = {
    val fields = mutable.ArrayBuffer[ExprDecl]()
    val names = mutable.HashSet[String]()
    var todo = theory.decls
    while (todo.nonEmpty) {
      val d = todo.head
      todo = todo.tail
      d match {
        case field: ExprDecl if field.dfO.isDefined && names.add(field.name) =>
          fields += field
        case incl: Include =>
          todo = todo ::: Checker.evaluateTheory(gc, incl.dom).decls
        case _ =>
      }
    }
    fields.toList
  }

  private def applyLambda(structPtr: IrValue, args: List[IrValue])(implicit gc: GlobalContext): IrVar = {
    // structPtr should be a SpecialStructs.lambda holding {fun_ptr, env_ptr}
    structPtr.tp match {
      case IrPtrType(tp) => tp match {
        case struct@IrStruct("lambda", List(IrFunType(ret, _), _)) =>
          val result = IrVar(ret, fresh("result"))
          val option = result.tp match {
            case IrVoidType => None
            case _ => Some(result)
          }
          val funPtr = loadField(struct, structPtr, 0)
          val envPtr = loadField(struct, structPtr, 1)


          ctx.emit(IrCall(option, funPtr, envPtr :: args))
          result
      }
    }
  }

  private def applyFunction(functionRef: IrFunctionRef, args: List[IrValue]): IrVar = {
    val result = IrVar(functionRef.tp.ret, fresh("result"))
    val option = result.tp match {
      case IrVoidType => None
      case _ => Some(result)
    }

    ctx.emit(IrCall(option, functionRef, args))
    result
  }

  private def storeInVariable(variable: Variable, value: IrValue): Unit = {
    if (!variable.mutable) throw new IllegalArgumentException(s"Variable ${variable.name} is not mutable")
    ctx.emit(IrStore(value, variable.irVar))
  }

  private def loadVariable(variable: Variable): IrValue = {
    variable.irVar.tp match {
      case tp: IrPtrType if variable.mutable => val result = IrVar(tp.to, fresh(variable.name))
        ctx.emit(IrLoad(result, variable.irVar))
        result
      case _ if !variable.mutable => variable.irVar
    }
  }

  private def compileDeclaration(d: Declaration)(implicit gc: GlobalContext): Unit = {
    d match {
      case _: TypeDecl =>
      case m: Module =>
        compileModule(m)(gc.enter(m))
    }
  }

  private def fresh(name: String): String = {
    val c = nameCount(name)
    nameCount.update(name, c + 1)
    s"${name}_$c"
  }

  private def storeField(struct: IrStruct, structPtr: IrValue, op: IrValue, fieldIndex: Int): Unit = {
    val fieldPtr = getFieldPointer(struct, structPtr, fieldIndex)
    ctx.emit(IrStore(op, fieldPtr))
  }

  // Stores the given value in heap allocated memory and returns a pointer to the memory
  private def boxValue(value: IrValue, name: String): IrVar = {
    val size = IrVar(IrIntType.I64, fresh("size"))
    ctx.emit(IrComputeSize(size, value.tp))

    val ptr = IrVar(IrPtrType(value.tp), fresh(name))
    ctx.emit(IrCall(Some(ptr), IrFunctionRef(SpecialFunctions.malloc), List(size)))
    ctx.emit(IrStore(value, ptr))

    ptr
  }

  private def loadField(struct: IrStruct, structPtr: IrValue, fieldIndex: Int): IrVar = {
    loadFromPointer(getFieldPointer(struct, structPtr, fieldIndex), fresh(s"${struct.name}_field$fieldIndex"))
  }

  private def getFieldPointer(struct: IrStruct, structPtr: IrValue, fieldIndex: Int): IrVar = {
    val fieldPtr = IrVar(IrPtrType(struct.fields(fieldIndex)), fresh(s"${struct.name}_field${fieldIndex}_ptr"))
    ctx.emit(IrGetElement(fieldPtr, struct, structPtr, List(0, fieldIndex)))
    fieldPtr
  }

  private def loadFromPointer(ptr: IrVar, name: String): IrVar = ptr.tp match {
    case IrPtrType(valueType) =>
      val value = IrVar(valueType, name)
      ctx.emit(IrLoad(value, ptr))
      value
    case _ => throw new IllegalArgumentException(s"Expected a pointer, found ${ptr.tp}")
  }

  private def compileModule(module: Module)(implicit gc: GlobalContext): Unit = {
    val theory = mainTheoryPath(gc.theory)
    val moduleName = if (theory.isRoot) TOP_LEVEL_STRUCT_NAME else theory.toString
    // Recursively traverse other declarations
    // We need to do this before traversing all expression declarations in the current module to prevent inner
    // modules from messing with the function context
    module.df.decls.foreach { case _: ExprDecl =>
    case _: Include =>
    case d => compileDeclaration(d)
    }

    if (!module.closed) {
      module.df.decls.collect{case d: ExprDecl if d.dfO.isDefined => d}.foreach { expr =>
        val re = RegionalEnvironment(None)
        inFrame(re) {
          inNewFunctionCtx {
            val result = compileExpression(expr.dfO.get)
            ctx.emit(IrReturn(result))
            val fun = IrFun(s"${moduleName}_${expr.name}", IrFunType(result.tp, Nil), Nil, ctx.buildBlocks())
            functions += fun
            IrFunctionRef(fun)
          }
        }
      }
    }
  }

  private def mallocStruct(struct: IrStruct): IrVar = {
    val size = IrVar(IrIntType.I64, fresh("size"))
    ctx.emit(IrComputeSize(size, struct))

    val structPtr = IrVar(IrPtrType(struct), fresh("struct_ptr"))
    ctx.emit(IrCall(Some(structPtr), IrFunctionRef(SpecialFunctions.malloc), List(size)))
    structPtr
  }

  private def loadClosedRef(r: ClosedRef)(implicit gc: GlobalContext): IrValue = {
    frame.region match {
      case Some(theoryHeaderPtr) =>
        gc.lookupRegional(r.name).map(d => TypeExpansion(gc, d)) match {
          case Some(ed: ExprDecl) =>
            // TODO When a value is loaded before it is initialized the Interpreter falls back to the defined value
            // see Interpreter.lookupRegional
            // test case: test/compiler/test/core/instance_mutable_closed_ref/main.pp
            val fieldType = llvmType(ed.tp)
            val fieldValuePtr = IrVar(IrPtrType(fieldType), fresh(s"field_value_ptr"))
            ctx.emit(IrCall(Some(fieldValuePtr), IrFunctionRef(SpecialFunctions.theoryGetField),
              List(theoryHeaderPtr, compileExpression(StringValue(r.name)))))
            loadFromPointer(fieldValuePtr, fresh(s"value_${r.name}"))
        }
      case None => throw new IllegalArgumentException("ClosedRef must be in a region")
    }
  }

  private def loadOpenRef(o: OpenRef)(implicit gc: GlobalContext): IrValue = {
    val path = o.path
    val modulePath = path.up
    //special case: generate IR for builtins
    if (path.head == "Uniformal") {
      val builtin = closureAdapter(loadBuiltin(path.names(1)))
      //builtin.signature
      val lambdaPtr = mallocStruct(SpecialStructs.lambda)
      storeField(SpecialStructs.lambda, lambdaPtr, IrFunctionRef(builtin), 0)
      storeField(SpecialStructs.lambda, lambdaPtr, IrNullValue, 1)

      return lambdaPtr
    }

    gc.lookupGlobal(path) match {
      case Some(d: ExprDecl) =>
        val moduleName = if (modulePath.isRoot) TOP_LEVEL_STRUCT_NAME else modulePath.toString
        applyFunction(IrFunctionRef(IrDeclFun(s"${moduleName}_${path.name}", IrFunType(llvmType(d.tp), Nil))), Nil)
    }
  }

  private def loadVarRef(o: VarRef)(implicit gc: GlobalContext): IrValue = {
    val variable = lookupLocal(o.name)
    loadVariable(variable)
  }

  private def closureAdapter(target: IrFunctionLike): IrFun = {
    closureAdapters.getOrElseUpdate(target.name, {
      val sig = target.signature
      val params = sig.params.zipWithIndex.map { case (tp, i) => IrVar(tp, s"arg$i") }
      val result = IrVar(sig.ret, "result")

      val call = IrCall(if (sig.ret == IrVoidType) None else Some(result), IrFunctionRef(target), params)
      val body = if (sig.ret == IrVoidType) List(call, IrReturnVoid) else List(call, IrReturn(result))
      val adapter = IrFun(s"${target.name}.closure", IrFunType(sig.ret, IrPtrType() :: sig.params),
        IrVar(IrPtrType(), "env") :: params, List(IrBlock("entry", body)))
      functions += adapter
      adapter
    })
  }

  private def loadBuiltin(name: String): IrFun = {
    val definition = builtins.Builtins.find(x => x.name == name)
      .getOrElse(throw new NotImplementedError(s"builtin $name doesn't have a signature"))

    //declare llvm builtin
    if(!functions.exists(x => x.name == definition.llvmName)) {
      val (decl, fun) = definition.generateFunction()
      //add function to lists
      declaredFunctions.append(decl)
      functions.append(fun)

      fun
    }else{
      functions.find(x => x.name == definition.llvmName).getOrElse(throw new NotImplementedError())
    }
  }

  private def llvmType(tp: Type)(implicit gc: GlobalContext): IrType = {
    tp match {
      case BoolType => IrIntType.I1
      case _: NumberType => IrIntType.I64
      case FunType(ins, out) => IrPtrType(SpecialStructs.lambda.copy(fields = List(IrFunType(llvmType(out), ins.variables.map(v => llvmType(v.tp))), IrPtrType())))
      case _: ClassType => IrPtrType()
      case ProdType(ExprContext(Nil)) => IrVoidType
      case u: UnknownType if u.known => llvmType(u.skipUnknown)
      case StringType => IrPtrType(IrConstChar(0))
      case ProdType(c) => findProdStruct(c.variables.reverse.map(v => llvmType(v.tp)))
      case OwnedType(_, _, owned) =>
        llvmType(owned)
      case _ => throw new IllegalArgumentException(s"Unsupported type: $tp")
    }
  }

  private def reduceTypeInfo(tp: IrType): IrType = tp match {
    case _: IrPtrType => IrPtrType()
    case _: IrFunType => IrPtrType()
    // Nested tuples are stored inline, so their field types must be reduced too to map to the same struct.
    case s: IrStruct => s.copy(fields = s.fields.map(reduceTypeInfo))
    case _ => tp
  }

  private def findProdStruct(types: List[IrType]): IrStruct = {
    // We reduce the type pointer type information to treat all pointers the same.
    // We don't need to create different structs for them.
    val reduced = types.map(reduceTypeInfo)

    val name = prodStructName.getOrElseUpdate(reduced, {
      val freshName = fresh("__prod_type")
      structs += IrStruct(freshName, reduced)
      freshName
    })

    // The struct we return should use the original types, because this type info is still useful during IR generation.
    IrStruct(name, types)
  }

  private def mainTheoryPath(theory: Theory): Path = {
    // The first include of a theory should always be the 'class type'
    theory.decls match {
      case ::(Include(OpenRef(p), _, _), _) => p
      case _ =>  throw new IllegalArgumentException(s"Theory declarations doesn't start with include")
    }
  }

  private def inFrame[A](f: RegionalEnvironment)(a: => A) = {
    regions ::= f
    try {a}
    finally {regions = regions.tail}
  }

  private def inNewFunctionCtx[A](a: => A) = {
    val prevCtx = ctx
    ctx = new FunctionContext
    ctx.insertBlock(ctx.newBlock("entry"))
    try {a}
    finally {
      ctx = prevCtx
    }
  }

  private case class BlockBuilder(label: String, instructions: mutable.ArrayBuffer[IrInstr] = mutable.ArrayBuffer()) {
    def add(i: IrInstr): Unit = instructions += i

    def lastInstruction: Option[IrInstr] = instructions.lastOption

    def build() = IrBlock(label, instructions.toList)
  }

  private class FunctionContext {
    private val blocks = mutable.ArrayBuffer[BlockBuilder]()
    private var currentBlock: BlockBuilder = _

    def newBlock(name: String): BlockBuilder = {
      BlockBuilder(fresh(name))
    }

    def insertBlock(b: BlockBuilder): Unit = {
      blocks += b
      currentBlock = b
    }

    def currentLabel: String = currentBlock.label

    // Whether the current block already ends with a terminator, so nothing may follow it.
    def isTerminated: Boolean = currentBlock.lastInstruction.exists {
      case _: IrReturn | IrReturnVoid | _: IRBranch | _: IrCondBranch | IrUnreachable => true
      case _ => false
    }

    def emit(instr: IrInstr): Unit = {
      currentBlock.add(instr)
    }

    def buildBlocks(): List[IrBlock] = blocks.map(_.build()).toList
  }
}
