import Target
import BlockDecay

open BlockDecay

/- Weiming Kong, On Lev's conjecture on random partial sums in finite abelian groups,
   proof of Lemma 1. Pair each chosen position with one reservoir position.
   The estimate uses only the two block sizes and the bound on the pair count. -/
theorem wishpool_solution : wishpool_target_prop := by
  intro G _ _ _ r B R c _ _ _ hR hc m hm hn
  obtain ⟨x,hx⟩ := hc
  let I := Fin (Fintype.card G)
  have hsize : 3 * ((Finset.univ : Finset I)ᶜ.card + 2*m) + 2*m ≤
      (Finset.univ : Finset I).card := by
    simp [I]
    omega
  have h := decay B c x R hx hR m (W := fun _ => 1) (by intro _ _ _ _ _; rfl) hsize hm
  have e : Fintype.card (Fin (Fintype.card G) ≃ G) = (Fintype.card G).factorial := by
    rw [Fintype.card_equiv (Fintype.equivFin G).symm]
    simp
  unfold levFourierCoeff
  rw [norm_div,Complex.norm_natCast,div_le_iff₀ (by exact_mod_cast Nat.factorial_pos _)]
  simp_rw [grouped]
  simpa only [total,one_mul,norm_one,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    mul_one,e] using h
