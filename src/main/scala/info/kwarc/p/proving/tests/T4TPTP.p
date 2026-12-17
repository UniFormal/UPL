thf(f1_type,type,f1 : ($int > $int)).
thf(f1_def,axiom,(![X : $int]:((f1 @ X) = ($sum @ X @ 1)))).
thf(f2_type,type,f2 : $int).
thf(f2_def,axiom,(![X : $int]:((f2 @ X) = ($sum @ X @ 1)))).
thf(f3_type,type,f3 : ($int > $int)).
thf(f3_def,axiom,(![X : $int]:((f3 @ X) = ($sum @ X @ 1)))).
thf(f4_type,type,f4 : ($int > $int)).
thf(f4_def,axiom,(![X : $int]:((f4 @ X) = ($sum @ X @ 1)))).
thf(f5_multiarg_type,type,f5_multiarg : ($int > $int > $int)).
thf(f5_multiarg_def,axiom,(![X : $int, Y : $int]:(((f5_multiarg @ X) @ Y) = ($sum @ X @ Y)))).
thf(f5_multiarg_applied_type,type,f5_multiarg_applied : $int).
thf(f5_multiarg_applied_def,axiom,(f5_multiarg_applied = ((f5_multiarg @ 0) @ 1))).
thf(f5_curried_type,type,f5_curried : ($int > $int > $int)).
thf(f5_curried_def,axiom,(![X : $int, Y : $int]:(((f5_curried @ X) @ Y) = ($sum @ X @ Y)))).
thf(f5_curried_applied_type,type,f5_curried_applied : $int).
thf(f5_curried_applied_def,axiom,(f5_curried_applied = ((f5_curried @ 0) @ 1))).
thf(f5_multiarg_variant_type,type,f5_multiarg_variant : ($int > $int > $int)).
thf(f5_multiarg_variant_def,axiom,(![X : $int, Y : $int]:(((f5_multiarg_variant @ X) @ Y) = ($sum @ X @ Y)))).
thf(owned_field_f1_type,type,owned_field_f1 : ($int > $int)).
thf(owned_field_f2_type,type,owned_field_f2 : $i).
thf(owned_field_f3_type,type,owned_field_f3 : ($int > $int)).
thf(owned_field_f4_type,type,owned_field_f4 : ($int > $int)).
thf(owned_field_f5_multiarg_type,type,owned_field_f5_multiarg : ($int > $int > $int)).
thf(owned_field_f5_multiarg_applied_type,type,owned_field_f5_multiarg_applied : $int).
thf(owned_field_f5_curried_type,type,owned_field_f5_curried : ($int > $int > $int)).
thf(owned_field_f5_curried_applied_type,type,owned_field_f5_curried_applied : $int).
thf(owned_field_f5_multiarg_variant_type,type,owned_field_f5_multiarg_variant : ($int > $int > $int)).
thf(owned_field_f1_def,axiom,(owned_field_f1 = (^ [X : $int] : ($sum @ X @ 1)))).
thf(owned_field_f2_def,axiom,(owned_field_f2 = (^ [X : $int] : ($sum @ X @ 1)))).
thf(owned_field_f3_def,axiom,(owned_field_f3 = (^ [X : $int] : ($sum @ X @ 1)))).
thf(owned_field_f4_def,axiom,(owned_field_f4 = (^ [X : $int] : ($sum @ X @ 1)))).
thf(owned_field_f5_multiarg_def,axiom,(owned_field_f5_multiarg = (^ [X : $int, Y : $int] : ($sum @ X @ Y)))).
thf(owned_field_f5_multiarg_applied_def,axiom,(owned_field_f5_multiarg_applied = ((owned_field_f5_multiarg @ 0) @ 1))).
thf(owned_field_f5_curried_def,axiom,(owned_field_f5_curried = (^ [X : $int] : (^ [Y : $int] : ($sum @ X @ Y))))).
thf(owned_field_f5_curried_applied_def,axiom,(owned_field_f5_curried_applied = ((owned_field_f5_curried @ 0) @ 1))).
thf(owned_field_f5_multiarg_variant_def,axiom,(owned_field_f5_multiarg_variant = (^ [X : $int, Y : $int] : ($sum @ X @ Y)))).
thf(goal,conjecture,((f3 @ 1) = (f1 @ 1))).
