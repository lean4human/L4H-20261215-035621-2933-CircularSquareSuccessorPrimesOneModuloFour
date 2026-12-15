import Target

private def SunSuccessor.destinations : Finset (Fin 23) := {1, 4, 7, 10, 13, 16, 19, 22}

private def SunSuccessor.predecessors : Finset (Fin 23) := {0, 3, 6, 9, 12, 15, 18}

private theorem SunSuccessor.predecessor_mem (i j : Fin 23)
    (hj : j ∈ SunSuccessor.destinations)
    (h : Nat.Prime (4 * (i.val ^ 2 + j.val) + 1)) :
    i ∈ SunSuccessor.predecessors := by
  have hresidue (b : Fin 23) : b ∈ SunSuccessor.destinations → b.val % 3 = 1 := by
    fin_cases b <;> decide
  have hjmod := hresidue j hj
  have hdiv : i.val % 3 = 0 := by
    by_contra hne
    have hk : i.val ^ 2 % 3 = 1 := by
      rw [Nat.pow_mod]
      have hi : i.val % 3 < 3 := Nat.mod_lt _ (by decide)
      interval_cases h : i.val % 3
      · exact (hne rfl).elim
      · decide
      · decide
    have hpmod : (4 * (i.val ^ 2 + j.val) + 1) % 3 = 0 := by
      rw [Nat.add_mod, Nat.mul_mod, Nat.add_mod (i.val ^ 2), hk, hjmod]
    have he := (Nat.dvd_prime_two_le h (by decide : 2 ≤ 3)).mp (Nat.dvd_of_mod_eq_zero hpmod)
    have hjpos : 0 < j.val := by omega
    omega
  have casesI (a : Fin 23) : a.val % 3 = 0 →
      a ∈ SunSuccessor.predecessors ∨ a = 21 := by
    fin_cases a <;> decide
  rcases casesI i hdiv with hi | rfl
  · exact hi
  · have composite (b : Fin 23) : b ∈ SunSuccessor.destinations →
        ¬ Nat.Prime (4 * ((21 : Fin 23).val ^ 2 + b.val) + 1) := by
      fin_cases b <;> decide +kernel
    exact (composite j hj h).elim

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  obtain ⟨e, he⟩ := h 22 (by decide)
  let predecessor (j : Fin 23) : Fin 23 := e ((finRotate 23).symm (e.symm j))
  have inj : Function.Injective predecessor :=
    e.injective.comp ((finRotate 23).symm.injective.comp e.symm.injective)
  have image_subset : SunSuccessor.destinations.image predecessor ⊆ SunSuccessor.predecessors := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    apply SunSuccessor.predecessor_mem (predecessor j) j hj
    have hp := he ((finRotate 23).symm (e.symm j))
    simpa [predecessor] using hp
  have hc := Finset.card_le_card image_subset
  rw [Finset.card_image_of_injective _ inj] at hc
  exact (by decide : ¬ SunSuccessor.destinations.card ≤ SunSuccessor.predecessors.card) hc
