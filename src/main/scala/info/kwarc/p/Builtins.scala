package info.kwarc.p

import scala.io.StdIn.readLine

class Uniformal(ip: Interpreter) {
  def print(as: List[Expression]): Expression = as.head match {
    case StringValue(v) => println(v); Unit.Value
    case s => ip.fail("not a string")(s)
  }
  def read(): Expression = {
    val s = readLine()
    StringValue(s)
  }

  def sin(as: List[Expression]): Expression = as.head match {
    case FloatValue(v) => FloatValue(math.sin(v))
    case x => ip.fail("float expected")(x)
  }

  def cos(as: List[Expression]): Expression = as.head match {
    case FloatValue(v) => FloatValue(math.cos(v))
    case x => ip.fail("float expected")(x)
  }
  def tan(as: List[Expression]): Expression = as.head match {
    case FloatValue(v) => FloatValue(math.tan(v))
    case x => ip.fail("float expected")(x)
  }

  def asin(as: List[Expression]): Expression = as.head match {
    case FloatValue(v) => FloatValue(math.asin(v))
    case x => ip.fail("float expected")(x)
  }

  def acos(as: List[Expression]): Expression = as.head match {
    case FloatValue(v) => FloatValue(math.acos(v))
    case x => ip.fail("float expected")(x)
  }
  def atan(as: List[Expression]): Expression = as.head match {
    case FloatValue(v) => FloatValue(math.atan(v))
    case x => ip.fail("float expected")(x)
  }

  def sinh(as: List[Expression]): Expression = as.head match {
    case FloatValue(v) => FloatValue(math.sinh(v))
    case x => ip.fail("float expected")(x)
  }

  def cosh(as: List[Expression]): Expression = as.head match {
    case FloatValue(v) => FloatValue(math.cosh(v))
    case x => ip.fail("float expected")(x)
  }
  def tanh(as: List[Expression]): Expression = as.head match {
    case FloatValue(v) => FloatValue(math.tanh(v))
    case x => ip.fail("float expected")(x)
  }

  def log(as: List[Expression]): Expression = as.head match {
    case FloatValue(v) => FloatValue(math.log(v))
    case x => ip.fail("float expected")(x)
  }
  def log10(as: List[Expression]): Expression = as.head match {
    case FloatValue(v) => FloatValue(math.log10(v))
    case x => ip.fail("float expected")(x)
  }
  def log2(as: List[Expression]): Expression = as.head match {
    case FloatValue(v) => FloatValue(math.log(v) / math.log(2))
    case x => ip.fail("float expected")(x)
  }

  def pow(as: List[Expression]): Expression = as match {
    case List(FloatValue(base), FloatValue(exp)) => FloatValue(math.pow(base, exp))
    case _ => ip.fail("float expected")(null)
  }

  def sqrt(as: List[Expression]): Expression = as.head match {
    case FloatValue(v) => FloatValue(math.sqrt(v))
    case x => ip.fail("float expected")(x)
  }



}