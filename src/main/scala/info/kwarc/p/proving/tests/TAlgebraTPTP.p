thf(univ_type,type,univ : $tType).
thf(rel_type,type,rel : (univ > univ > $o)).
thf(refl,axiom,(![X : univ]:((rel @ X) @ X))).
thf(trans,axiom,(![X : univ, Y : univ, Z : univ]:((((rel @ X) @ Y) & ((rel @ Y) @ Z)) => ((rel @ X) @ Z)))).
thf(sym,axiom,(![X : univ, Y : univ]:(((rel @ X) @ Y) => ((rel @ Y) @ X)))).
thf(per_type,type,per : $i).
thf(perapply_type,type,perapply : (univ > univ > $o)).
thf(owned_per_rel_type,type,owned_per_rel : (univ > univ > $o)).
thf(perapply_def,axiom,(perapply = owned_per_rel)).
thf(op_type,type,op : (univ > univ > univ)).
thf(op_per,axiom,(![X1 : univ, X2 : univ, Y1 : univ, Y2 : univ]:((((perapply @ X1) @ Y1) & ((perapply @ X2) @ Y2)) => ((perapply @ ((op @ X1) @ Y1)) @ ((op @ X2) @ Y2))))).
thf(assoc,axiom,(![X : univ, Y : univ, Z : univ]:(((op @ X) @ ((op @ Y) @ Z)) = ((op @ ((op @ X) @ Y)) @ Z)))).
thf(comm,axiom,(![X : univ, Y : univ]:(((op @ X) @ Y) = ((op @ Y) @ X)))).
thf(e_type,type,e : univ).
thf(neutL,axiom,(![X : univ]:(((op @ e) @ X) = X))).
thf(neutR,axiom,(![X : univ]:(((op @ X) @ e) = X))).
thf(e_per,axiom,((perapply @ e) @ e)).
thf(idem,axiom,(![X : univ]:(((op @ X) @ X) = X))).
thf(inv_type,type,inv : (univ > univ)).
thf(invL,axiom,(![X : univ]:(((op @ X) @ (inv @ X)) = e))).
thf(invR,axiom,(![X : univ]:(((op @ (inv @ X)) @ X) = e))).
thf(inv_per,axiom,(![X : univ, Y : univ]:(((perapply @ X) @ Y) => ((perapply @ (inv @ X)) @ (inv @ Y))))).
thf(add_type,type,add : $i).
thf(mult_type,type,mult : $i).
thf(intAdd_type,type,intAdd : $int).
thf(owned_intAdd_op_type,type,owned_intAdd_op : (univ > univ > univ)).
thf(owned_intAdd_op_def,axiom,(owned_intAdd_op = (^ [X : univ, Y : univ] : ($sum @ X @ Y)))).
thf(intMult_type,type,intMult : $int).
thf(owned_intMult_op_type,type,owned_intMult_op : (univ > univ > univ)).
thf(owned_intMult_op_def,axiom,(owned_intMult_op = (^ [X : univ, Y : univ] : ($product @ X @ Y)))).
thf(intAddMult_type,type,intAddMult : $int).
thf(owned_intAddMult_add_type,type,owned_intAddMult_add : $int).
thf(owned_intAddMult_mult_type,type,owned_intAddMult_mult : $int).
thf(owned_intAddMult_add_def,axiom,(owned_intAddMult_add = intAdd)).
thf(owned_intAddMult_mult_def,axiom,(owned_intAddMult_mult = intMult)).
thf(owned_mult_inv_type,type,owned_mult_inv : (univ > univ)).
thf(owned_add_e_type,type,owned_add_e : univ).
thf(inv_zero,axiom,((owned_mult_inv @ owned_add_e) = owned_add_e)).
thf(owned_relation_rel_type,type,owned_relation_rel : (univ > univ > $o)).
thf(owned_reflexive_rel_type,type,owned_reflexive_rel : (univ > univ > $o)).
thf(owned_reflexive_refinement_refl,axiom,(![X : univ]:((owned_reflexive_rel @ X) @ X))).
thf(owned_transitive_rel_type,type,owned_transitive_rel : (univ > univ > $o)).
thf(owned_transitive_refinement_trans,axiom,(![X : univ, Y : univ, Z : univ]:((((owned_transitive_rel @ X) @ Y) & ((owned_transitive_rel @ Y) @ Z)) => ((owned_transitive_rel @ X) @ Z)))).
thf(owned_symmetric_rel_type,type,owned_symmetric_rel : (univ > univ > $o)).
thf(owned_symmetric_refinement_sym,axiom,(![X : univ, Y : univ]:(((owned_symmetric_rel @ X) @ Y) => ((owned_symmetric_rel @ Y) @ X)))).
thf(owned_preorder_reflexive_refl,axiom,(![X : univ]:((perapply @ X) @ X))).
thf(owned_preorder_transitive_trans,axiom,(![X : univ, Y : univ, Z : univ]:((((perapply @ X) @ Y) & ((perapply @ Y) @ Z)) => ((perapply @ X) @ Z)))).
thf(owned_pER_symmetric_sym,axiom,(![X : univ, Y : univ]:(((perapply @ X) @ Y) => ((perapply @ Y) @ X)))).
thf(owned_pER_transitive_trans,axiom,(![X : univ, Y : univ, Z : univ]:((((perapply @ X) @ Y) & ((perapply @ Y) @ Z)) => ((perapply @ X) @ Z)))).
thf(owned_subCarrier_per_type,type,owned_subCarrier_per : $i).
thf(owned_subCarrier_perapply_type,type,owned_subCarrier_perapply : (univ > univ > $o)).
thf(owned_subCarrier_perapply_def,axiom,(owned_subCarrier_perapply = owned_subCarrier_per_rel)).
thf(owned_magma_op_type,type,owned_magma_op : (univ > univ > univ)).
thf(owned_subMagma_per_type,type,owned_subMagma_per : $i).
thf(owned_subMagma_perapply_type,type,owned_subMagma_perapply : (univ > univ > $o)).
thf(owned_subMagma_op_type,type,owned_subMagma_op : (univ > univ > univ)).
thf(owned_subMagma_perapply_def,axiom,(owned_subMagma_perapply = owned_subMagma_per_rel)).
thf(owned_subMagma_refinement_op_per,axiom,(![X1 : univ, X2 : univ, Y1 : univ, Y2 : univ]:((((owned_subMagma_perapply @ X1) @ Y1) & ((owned_subMagma_perapply @ X2) @ Y2)) => ((owned_subMagma_perapply @ ((owned_subMagma_op @ X1) @ Y1)) @ ((owned_subMagma_op @ X2) @ Y2))))).
thf(owned_semigroup_op_type,type,owned_semigroup_op : (univ > univ > univ)).
thf(owned_semigroup_refinement_assoc,axiom,(![X : univ, Y : univ, Z : univ]:(((owned_semigroup_op @ X) @ ((owned_semigroup_op @ Y) @ Z)) = ((owned_semigroup_op @ ((owned_semigroup_op @ X) @ Y)) @ Z)))).
thf(owned_abelian_op_type,type,owned_abelian_op : (univ > univ > univ)).
thf(owned_abelian_refinement_comm,axiom,(![X : univ, Y : univ]:(((owned_abelian_op @ X) @ Y) = ((owned_abelian_op @ Y) @ X)))).
thf(owned_pointed_op_type,type,owned_pointed_op : (univ > univ > univ)).
thf(owned_pointed_e_type,type,owned_pointed_e : univ).
thf(owned_monoid_e_type,type,owned_monoid_e : univ).
thf(owned_monoid_refinement_neutL,axiom,(![X : univ]:(((op @ owned_monoid_e) @ X) = X))).
thf(owned_monoid_refinement_neutR,axiom,(![X : univ]:(((op @ X) @ owned_monoid_e) = X))).
thf(owned_subMonoid_subMagma_op_per,axiom,(![X1 : univ, X2 : univ, Y1 : univ, Y2 : univ]:((((perapply @ X1) @ Y1) & ((perapply @ X2) @ Y2)) => ((perapply @ ((op @ X1) @ Y1)) @ ((op @ X2) @ Y2))))).
thf(owned_subMonoid_monoid_neutL,axiom,(![X : univ]:(((op @ e) @ X) = X))).
thf(owned_subMonoid_monoid_neutR,axiom,(![X : univ]:(((op @ X) @ e) = X))).
thf(owned_subMonoid_refinement_e_per,axiom,((perapply @ e) @ e)).
thf(owned_idempotent_op_type,type,owned_idempotent_op : (univ > univ > univ)).
thf(owned_idempotent_refinement_idem,axiom,(![X : univ]:(((owned_idempotent_op @ X) @ X) = X))).
thf(owned_semilattice_abelian_comm,axiom,(![X : univ, Y : univ]:(((op @ X) @ Y) = ((op @ Y) @ X)))).
thf(owned_semilattice_idempotent_idem,axiom,(![X : univ]:(((op @ X) @ X) = X))).
thf(owned_boundedSemilattice_monoid_neutL,axiom,(![X : univ]:(((op @ e) @ X) = X))).
thf(owned_boundedSemilattice_monoid_neutR,axiom,(![X : univ]:(((op @ X) @ e) = X))).
thf(owned_group_inv_type,type,owned_group_inv : (univ > univ)).
thf(owned_group_monoid_neutL,axiom,(![X : univ]:(((op @ e) @ X) = X))).
thf(owned_group_monoid_neutR,axiom,(![X : univ]:(((op @ X) @ e) = X))).
thf(owned_group_refinement_invL,axiom,(![X : univ]:(((op @ X) @ (owned_group_inv @ X)) = e))).
thf(owned_group_refinement_invR,axiom,(![X : univ]:(((op @ (owned_group_inv @ X)) @ X) = e))).
thf(owned_subGroup_inv_type,type,owned_subGroup_inv : (univ > univ)).
thf(owned_subGroup_subMonoid_e_per,axiom,((perapply @ e) @ e)).
thf(owned_subGroup_group_invL,axiom,(![X : univ]:(((op @ X) @ (owned_subGroup_inv @ X)) = e))).
thf(owned_subGroup_group_invR,axiom,(![X : univ]:(((op @ (owned_subGroup_inv @ X)) @ X) = e))).
thf(owned_subGroup_refinement_inv_per,axiom,(![X : univ, Y : univ]:(((perapply @ X) @ Y) => ((perapply @ (owned_subGroup_inv @ X)) @ (owned_subGroup_inv @ Y))))).
thf(owned_abelianGroup_inv_type,type,owned_abelianGroup_inv : (univ > univ)).
thf(owned_abelianGroup_group_invL,axiom,(![X : univ]:(((op @ X) @ (owned_abelianGroup_inv @ X)) = e))).
thf(owned_abelianGroup_group_invR,axiom,(![X : univ]:(((op @ (owned_abelianGroup_inv @ X)) @ X) = e))).
thf(owned_abelianGroup_abelian_comm,axiom,(![X : univ, Y : univ]:(((op @ X) @ Y) = ((op @ Y) @ X)))).
thf(owned_biMagma_add_type,type,owned_biMagma_add : $i).
thf(owned_biMagma_mult_type,type,owned_biMagma_mult : $i).
thf(owned_biMagma_add_op_type,type,owned_biMagma_add_op : (univ > univ > univ)).
thf(owned_biMagma_mult_op_type,type,owned_biMagma_mult_op : (univ > univ > univ)).
thf(owned_rng_add_type,type,owned_rng_add : $i).
thf(owned_rng_mult_type,type,owned_rng_mult : $i).
thf(owned_rng_add_op_type,type,owned_rng_add_op : (univ > univ > univ)).
thf(owned_rng_mult_op_type,type,owned_rng_mult_op : (univ > univ > univ)).
thf(owned_rng_add_inv_type,type,owned_rng_add_inv : (univ > univ)).
thf(owned_rng_add_group_invL,axiom,(![X : univ]:(((op @ X) @ (owned_rng_add_inv @ X)) = e))).
thf(owned_rng_add_group_invR,axiom,(![X : univ]:(((op @ (owned_rng_add_inv @ X)) @ X) = e))).
thf(owned_rng_add_abelian_comm,axiom,(![X : univ, Y : univ]:(((op @ X) @ Y) = ((op @ Y) @ X)))).
thf(owned_rng_mult_refinement_assoc,axiom,(![X : univ, Y : univ, Z : univ]:(((owned_rng_mult_op @ X) @ ((owned_rng_mult_op @ Y) @ Z)) = ((owned_rng_mult_op @ ((owned_rng_mult_op @ X) @ Y)) @ Z)))).
thf(owned_ring_add_type,type,owned_ring_add : $i).
thf(owned_ring_mult_type,type,owned_ring_mult : $i).
thf(owned_ring_add_inv_type,type,owned_ring_add_inv : (univ > univ)).
thf(owned_ring_add_group_invL,axiom,(![X : univ]:(((op @ X) @ (owned_ring_add_inv @ X)) = e))).
thf(owned_ring_add_group_invR,axiom,(![X : univ]:(((op @ (owned_ring_add_inv @ X)) @ X) = e))).
thf(owned_ring_add_abelian_comm,axiom,(![X : univ, Y : univ]:(((op @ X) @ Y) = ((op @ Y) @ X)))).
thf(owned_ring_mult_op_type,type,owned_ring_mult_op : (univ > univ > univ)).
thf(owned_ring_mult_refinement_assoc,axiom,(![X : univ, Y : univ, Z : univ]:(((owned_ring_mult_op @ X) @ ((owned_ring_mult_op @ Y) @ Z)) = ((owned_ring_mult_op @ ((owned_ring_mult_op @ X) @ Y)) @ Z)))).
thf(owned_ring_mult_e_type,type,owned_ring_mult_e : univ).
thf(owned_ring_mult_refinement_neutL,axiom,(![X : univ]:(((op @ owned_ring_mult_e) @ X) = X))).
thf(owned_ring_mult_refinement_neutR,axiom,(![X : univ]:(((op @ X) @ owned_ring_mult_e) = X))).
thf(owned_abelianRing_mult_type,type,owned_abelianRing_mult : $i).
thf(owned_abelianRing_mult_e_type,type,owned_abelianRing_mult_e : univ).
thf(owned_abelianRing_mult_refinement_neutL,axiom,(![X : univ]:(((op @ owned_abelianRing_mult_e) @ X) = X))).
thf(owned_abelianRing_mult_refinement_neutR,axiom,(![X : univ]:(((op @ X) @ owned_abelianRing_mult_e) = X))).
thf(owned_abelianRing_mult_op_type,type,owned_abelianRing_mult_op : (univ > univ > univ)).
thf(owned_abelianRing_mult_refinement_comm,axiom,(![X : univ, Y : univ]:(((owned_abelianRing_mult_op @ X) @ Y) = ((owned_abelianRing_mult_op @ Y) @ X)))).
thf(owned_semiField_mult_type,type,owned_semiField_mult : $i).
thf(owned_semiField_mult_inv_type,type,owned_semiField_mult_inv : (univ > univ)).
thf(owned_semiField_refinement_inv_zero,axiom,((owned_semiField_mult_inv @ owned_add_e) = owned_add_e)).
thf(owned_semiField_mult_op_type,type,owned_semiField_mult_op : (univ > univ > univ)).
thf(owned_semiField_mult_refinement_comm,axiom,(![X : univ, Y : univ]:(((owned_semiField_mult_op @ X) @ Y) = ((owned_semiField_mult_op @ Y) @ X)))).
thf(owned_semiField_mult_per_type,type,owned_semiField_mult_per : $i).
thf(owned_semiField_mult_subGroup_inv_per,axiom,(![X : univ, Y : univ]:(((perapply @ X) @ Y) => ((perapply @ (inv @ X)) @ (inv @ Y))))).
thf(owned_field_mult_type,type,owned_field_mult : $i).
thf(owned_field_mult_inv_type,type,owned_field_mult_inv : (univ > univ)).
thf(owned_field_semiField_inv_zero,axiom,((owned_field_mult_inv @ owned_add_e) = owned_add_e)).
thf(owned_field_mult_per_type,type,owned_field_mult_per : $i).
thf(owned_field_mult_subGroup_inv_per,axiom,(![X : univ, Y : univ]:(((perapply @ X) @ Y) => ((perapply @ (inv @ X)) @ (inv @ Y))))).
thf(owned_field_mult_op_type,type,owned_field_mult_op : (univ > univ > univ)).
thf(owned_field_mult_refinement_comm,axiom,(![X : univ, Y : univ]:(((owned_field_mult_op @ X) @ Y) = ((owned_field_mult_op @ Y) @ X)))).
thf(goal,conjecture,((owned_mult_inv @ owned_add_e) = owned_add_e)).
