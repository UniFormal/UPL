theory{
type univ
rel: (univ,univ) -> bool # infix %
sym:--- x % y => y % x
trans:--- x % y & y % z => x % z
c: |- Forall ((x % y) => ((x % x) & (y % y))) = ???
}