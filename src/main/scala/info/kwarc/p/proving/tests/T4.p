theory{
        f1 : int -> int = (X:int) -> X+1
        f2 = (X:int) -> X+1
        f3 : int -> int = X -> X+1
        f4 : int -> _ = X -> X+1
        f5_multiarg: (int,int) -> int = (X,Y) -> X+Y
        f5_multiarg_applied = f5_multiarg(0,1)
        f5_curried:   int -> int -> int = X -> Y -> X+Y
        f5_curried_applied = f5_curried(0)(1)
        f5_multiarg_variant(X: int,Y:int): int = X+Y
        f1f2: |- f3(1) == f1(1) = ???
}