
theory Carrier {
    type univ
}
theory Relation {
    include Carrier
    rel: (univ,univ) -> bool # infix %
}
theory Symmetric {
    include Relation
    sym:--- x % y => y % x
}
theory Transitive {
    include Relation
    trans:--- x % y & y % z => x % z
}
theory PER {
    include Symmetric
    include Transitive
}
theory Concrete {
    r: PER = PER {
    rel: (univ,univ) -> bool = (x:univ,y:univ) -> x == y
    sym = ???
    trans = ???
  }
}