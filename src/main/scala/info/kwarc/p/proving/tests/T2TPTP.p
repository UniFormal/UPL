thf(univ_type,type,univ : $tType).
thf(rel_type,type,rel : (univ > univ > $o)).
thf(sym,axiom,(![X : univ, Y : univ]:(((rel @ X) @ Y) => ((rel @ Y) @ X)))).
thf(trans,axiom,(![X : univ, Y : univ, Z : univ]:((((rel @ X) @ Y) & ((rel @ Y) @ Z)) => ((rel @ X) @ Z)))).
thf(owned_field_rel_type,type,owned_field_rel : (univ > univ > $o)).
thf(owned_field_refinement_sym,axiom,(![X : univ, Y : univ]:(((owned_field_rel @ X) @ Y) => ((owned_field_rel @ Y) @ X)))).
thf(owned_field_refinement_trans,axiom,(![X : univ, Y : univ, Z : univ]:((((owned_field_rel @ X) @ Y) & ((owned_field_rel @ Y) @ Z)) => ((owned_field_rel @ X) @ Z)))).
thf(goal,conjecture,(![X : univ, Y : univ]:(((rel @ X) @ Y) => (((rel @ X) @ X) & ((rel @ Y) @ Y))))).
