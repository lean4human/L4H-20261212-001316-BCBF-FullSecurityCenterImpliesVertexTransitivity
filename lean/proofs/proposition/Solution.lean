import Target

-- Graph and distance proof adapted from the author’s graph median proof, CC BY 4.0.
-- Vertices 0, 1, 2 form the triangle in the complement.
-- Vertices 3, 4, 5, 6 form the four-cycle in the complement.
private def medianGraph : SimpleGraph (Fin 7) where
  Adj x y := x ≠ y ∧ ¬ (x.val < 3 ∧ y.val < 3 ∨
    (3 ≤ x.val ∧ 3 ≤ y.val ∧ x.val % 2 ≠ y.val % 2))
  symm := ⟨by
    intro x y h
    refine ⟨h.1.symm, ?_⟩
    rintro (⟨hy, hx⟩ | ⟨hy, hx, hparity⟩)
    · exact h.2 (Or.inl ⟨hx, hy⟩)
    · exact h.2 (Or.inr ⟨hx, hy, hparity.symm⟩)⟩
  loopless := ⟨fun x h => h.1 rfl⟩

private instance : DecidableRel medianGraph.Adj := fun x y => by
  change Decidable (x ≠ y ∧ ¬ (x.val < 3 ∧ y.val < 3 ∨
    (3 ≤ x.val ∧ 3 ≤ y.val ∧ x.val % 2 ≠ y.val % 2)))
  infer_instance

private theorem medianGraph_two_step (x y : Fin 7) :
    x = y ∨ medianGraph.Adj x y ∨ ∃ z, medianGraph.Adj x z ∧ medianGraph.Adj z y := by
  fin_cases x <;> fin_cases y <;> decide

private theorem medianGraph_connected : medianGraph.Connected := by
  refine SimpleGraph.Connected.mk ?_
  intro x y
  rcases medianGraph_two_step x y with rfl | h | ⟨z, hxz, hzy⟩
  · exact ⟨.nil⟩
  · exact ⟨.cons h .nil⟩
  · exact ⟨.cons hxz (.cons hzy .nil)⟩

private theorem medianGraph_dist (x y : Fin 7) :
    medianGraph.dist x y = if x = y then 0 else if medianGraph.Adj x y then 1 else 2 := by
  by_cases heq : x = y
  · subst y
    simp
  · by_cases hadj : medianGraph.Adj x y
    · simp [heq, hadj]
    · obtain ⟨z, hxz, hzy⟩ := (medianGraph_two_step x y).resolve_left heq |>.resolve_left hadj
      have hle := SimpleGraph.dist_le (.cons hxz (.cons hzy .nil))
      have hgt := medianGraph_connected.one_lt_dist_of_ne_of_not_adj heq hadj
      simpa [heq, hadj] using (show medianGraph.dist x y = 2 by
        simp at hle
        omega)

private def hasAdjacentNonneighbors (x : Fin 7) : Prop :=
  ∃ a b : Fin 7, a ≠ x ∧ b ≠ x ∧ ¬ medianGraph.Adj x a ∧
    ¬ medianGraph.Adj x b ∧ medianGraph.Adj a b

private theorem medianGraph_separates (σ : SimpleGraph.Iso medianGraph medianGraph)
    (hσ : σ 0 = 3) : False := by
  have hzero : ¬ hasAdjacentNonneighbors 0 := by
    unfold hasAdjacentNonneighbors
    decide
  have hthree : hasAdjacentNonneighbors 3 := by
    unfold hasAdjacentNonneighbors
    decide
  obtain ⟨a, b, ha, hb, hna, hnb, hab⟩ := hthree
  apply hzero
  have hi : σ.symm 3 = 0 := by rw [← hσ]; exact σ.symm_apply_apply _
  refine ⟨σ.symm a, σ.symm b, ?_, ?_, ?_, ?_, σ.symm.map_adj_iff.mpr hab⟩
  · rw [← hi]
    exact fun h => ha (σ.symm.injective h)
  · rw [← hi]
    exact fun h => hb (σ.symm.injective h)
  · rw [← hi, σ.symm.map_adj_iff]
    exact hna
  · rw [← hi, σ.symm.map_adj_iff]
    exact hnb

private def modelDistance (x y : Fin 7) : ℕ :=
  if x = y then 0 else if medianGraph.Adj x y then 1 else 2

private theorem modelDistance_eq (x y : Fin 7) : medianGraph.dist x y = modelDistance x y :=
  medianGraph_dist x y

private theorem finite_closer_counts_equal (u v : Fin 7) :
    Fintype.card {x : Fin 7 // modelDistance x u < modelDistance x v} =
      Fintype.card {x : Fin 7 // modelDistance x v < modelDistance x u} := by
  fin_cases u <;> fin_cases v <;> decide

private theorem closer_counts_equal (u v : Fin 7) :
    Nat.card {x : Fin 7 // medianGraph.dist x u < medianGraph.dist x v} =
      Nat.card {x : Fin 7 // medianGraph.dist x v < medianGraph.dist x u} := by
  simp only [modelDistance_eq, Nat.card_eq_fintype_card]
  exact finite_closer_counts_equal u v

private noncomputable def securityMargin (u v : Fin 7) : ℤ :=
  Int.ofNat (Nat.card {x : Fin 7 // medianGraph.dist x u < medianGraph.dist x v}) -
    Int.ofNat (Nat.card {x : Fin 7 // medianGraph.dist x v < medianGraph.dist x u})

private theorem securityMargin_zero (u v : Fin 7) : securityMargin u v = 0 := by
  unfold securityMargin
  rw [closer_counts_equal u v, sub_self]

private theorem securityNumber_zero (u : Fin 7) :
    (∀ w, w ≠ u → 0 ≤ securityMargin u w) ∧
      ∃ w, w ≠ u ∧ securityMargin u w = 0 := by
  constructor
  · intro w _
    simp [securityMargin_zero]
  · have hexists (v : Fin 7) : ∃ w : Fin 7, w ≠ v := by fin_cases v <;> decide
    obtain ⟨w, hw⟩ := hexists u
    exact ⟨w, hw, securityMargin_zero u w⟩

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  obtain ⟨σ, hσ⟩ := h 7 medianGraph medianGraph_connected
    (fun u v _ => ⟨0, securityNumber_zero u, securityNumber_zero v⟩) 0 3
  exact medianGraph_separates σ hσ
