thf(univ_type,type,univ : $tType).
thf(rel_type,type,rel : (univ > univ > $o)).
thf(sym,axiom,(![X : univ, Y : univ]:(((rel @ X) @ Y) => ((rel @ Y) @ X)))).
thf(trans,axiom,(![X : univ, Y : univ, Z : univ]:((((rel @ X) @ Y) & ((rel @ Y) @ Z)) => ((rel @ X) @ Z)))).
thf(r_type,type,r : $i).
thf(owned_r_rel_type,type,owned_r_rel : (univ > univ > $o)).
thf(owned_r_rel_def,axiom,(owned_r_rel = (^ [X : univ, Y : univ] : (X = Y)))).
thf(owned_relation_rel_type,type,owned_relation_rel : (univ > univ > $o)).
thf(owned_symmetric_rel_type,type,owned_symmetric_rel : (univ > univ > $o)).
thf(owned_symmetric_refinement_sym,axiom,(![X : univ, Y : univ]:(((owned_symmetric_rel @ X) @ Y) => ((owned_symmetric_rel @ Y) @ X)))).
thf(owned_transitive_rel_type,type,owned_transitive_rel : (univ > univ > $o)).
thf(owned_transitive_refinement_trans,axiom,(![X : univ, Y : univ, Z : univ]:((((owned_transitive_rel @ X) @ Y) & ((owned_transitive_rel @ Y) @ Z)) => ((owned_transitive_rel @ X) @ Z)))).
thf(owned_pER_symmetric_sym,axiom,(![X : univ, Y : univ]:(((rel @ X) @ Y) => ((rel @ Y) @ X)))).
thf(owned_pER_transitive_trans,axiom,(![X : univ, Y : univ, Z : univ]:((((rel @ X) @ Y) & ((rel @ Y) @ Z)) => ((rel @ X) @ Z)))).
thf(owned_concrete_r_type,type,owned_concrete_r : $i).
thf(owned_concrete_r_rel_type,type,owned_concrete_r_rel : (univ > univ > $o)).
thf(owned_concrete_r_rel_def,axiom,(owned_concrete_r_rel = (^ [X : univ, Y : univ] : (X = Y)))).
thf(goal,conjecture,(![X : univ, Y : univ]:(((rel @ X) @ Y) => ((rel @ Y) @ X)))).
