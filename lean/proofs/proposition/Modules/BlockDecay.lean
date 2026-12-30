import Target
open Finset
open scoped ComplexConjugate BigOperators
noncomputable section
namespace BlockDecay
variable {I G : Type} [Fintype I] [DecidableEq I] [AddCommGroup G] [Fintype G] [DecidableEq G]

def avg (x y : ℂ) : ℂ := (x+y)/2

/- A tangent bound reduces the norm to a real part, which sums exactly. -/
lemma tangent {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖avg x y‖ ≤ 17/24 + (x * conj y).re / 3 := by
  have e : ‖x+y‖^2 = 2 + 2 * (x * conj y).re := by
    rw [Complex.sq_norm,Complex.normSq_add,← Complex.sq_norm,← Complex.sq_norm,hx,hy]
    ring
  unfold avg
  rw [norm_div,Complex.norm_ofNat]
  nlinarith [sq_nonneg (‖x+y‖-3/2)]

omit [DecidableEq G] in
lemma square (s : Finset I) (σ : I ≃ G) (χ : AddChar G ℂ) (hc : χ ≠ 1)
    (hs : 3 * sᶜ.card ≤ s.card) :
    (∑ i ∈ s, ∑ j ∈ s, ‖avg (χ (σ i)) (χ (σ j))‖) ≤
      (s.card : ℝ) * s.card * (3/4) := by
  let f := fun i => χ (σ i)
  have h : ‖∑ i ∈ s, f i‖ ≤ (sᶜ.card : ℝ) := by
    have he := sum_add_sum_compl s f
    rw [show ∑ i, f i = 0 from (σ.sum_comp χ).trans (AddChar.sum_eq_zero_of_ne_one hc)] at he
    rw [eq_neg_of_add_eq_zero_left he, norm_neg]
    apply le_trans (norm_sum_le _ _)
    simp [f,AddChar.norm_apply]
  have q : (∑ i ∈ s, ∑ j ∈ s, (f i * conj (f j)).re) = ‖∑ i ∈ s, f i‖ ^ 2 := by
    simp_rw [← Complex.re_sum,← mul_sum,← sum_mul,← map_sum,Complex.mul_conj,
      Complex.ofReal_re,Complex.sq_norm]
  refine le_trans (b := ∑ i ∈ s, ∑ j ∈ s, (17/24 + (f i * conj (f j)).re / 3))
    (sum_le_sum fun i _ => sum_le_sum fun j _ => tangent (χ.norm_apply _) (χ.norm_apply _)) ?_
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,← sum_div,q]
  have hb : 3 * (sᶜ.card : ℝ) ≤ s.card := by exact_mod_cast hs
  nlinarith [pow_le_pow_left₀ (show 0 ≤ 3 * ‖∑ i ∈ s, f i‖ by positivity)
    (show 3 * ‖∑ i ∈ s, f i‖ ≤ s.card by linarith) 2]

def Stable (s : Finset I) (W : (I ≃ G) → ℂ) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, ∀ σ : I ≃ G, W ((Equiv.swap a b).trans σ) = W σ

variable {s : Finset I} {W : (I ≃ G) → ℂ} {a b : I} {χ : AddChar G ℂ}

omit [AddCommGroup G] in
lemma permute {M : Type} [AddCommMonoid M] (a b : I) (F : (I ≃ G) → M) :
    ∑ σ : I ≃ G, F ((Equiv.swap a b).trans σ) = ∑ σ, F σ :=
  (Equiv.equivCongr (Equiv.swap a b).symm (Equiv.refl G)).sum_comp F

def cost (χ : AddChar G ℂ) (W : (I ≃ G) → ℂ) (i j : I) :=
  ∑ σ : I ≃ G, ‖W σ‖ * ‖avg (χ (σ i)) (χ (σ j))‖

/- Swaps preserve the previously absorbed factors. Diagonal pairs have
   cost at least as large as any off-diagonal pair. -/
lemma uniform (hW : Stable s W) (ha : a ∈ s) (hb : b ∈ s) (hne : a ≠ b)
    (i : I) (hi : i ∈ s) (j : I) (hj : j ∈ s) :
    cost χ W a b ≤ cost χ W i j := by
  have comm (x y : I) : cost χ W x y = cost χ W y x := by
    simp only [cost,avg,add_comm]
  have move (x y z : I) (hx : x ∈ s) (hy : y ∈ s) (xz : x ≠ z) (yz : y ≠ z) :
      cost χ W x z = cost χ W y z := by
    unfold cost
    rw [← permute x y (fun σ : I ≃ G => ‖W σ‖ * ‖avg (χ (σ x)) (χ (σ z))‖)]
    simp only [hW x hx y hy, Equiv.trans_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne xz.symm yz.symm]
  by_cases e : i = j
  · subst j
    apply sum_le_sum
    intro σ _
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [show avg (χ (σ i)) (χ (σ i)) = χ (σ i) by unfold avg; ring, χ.norm_apply]
    rw [avg,norm_div,Complex.norm_ofNat]
    have h := norm_add_le (χ (σ a)) (χ (σ b))
    rw [χ.norm_apply,χ.norm_apply] at h
    linarith
  apply le_of_eq
  by_cases e' : i = b
  · subst i
    rw [move a j b ha hj hne (Ne.symm e),comm]
  rw [move a i b ha hi hne e',comm i b,move b j i hb hj (Ne.symm e') (Ne.symm e),comm]

lemma step (hW : Stable s W) (ha : a ∈ s) (hb : b ∈ s) (hne : a ≠ b)
    (hc : χ ≠ 1) (hs : 3 * sᶜ.card ≤ s.card) :
    cost χ W a b ≤ (3/4) * ∑ σ, ‖W σ‖ := by
  have hp : 0 < (s.card : ℝ) := by exact_mod_cast card_pos.mpr ⟨a,ha⟩
  apply le_of_mul_le_mul_left _ (mul_pos hp hp)
  calc
    _ = ∑ _i ∈ s, ∑ _j ∈ s, cost χ W a b := by simp [mul_assoc]
    _ ≤ ∑ i ∈ s, ∑ j ∈ s, cost χ W i j :=
      sum_le_sum fun i hi => sum_le_sum fun j hj => uniform hW ha hb hne i hi j hj
    _ = ∑ σ : I ≃ G, ‖W σ‖ * ∑ i ∈ s, ∑ j ∈ s, ‖avg (χ (σ i)) (χ (σ j))‖ := by
      unfold cost
      simp_rw [mul_sum]
      rw [sum_comm (s := univ)]
      exact sum_congr rfl fun i _ => sum_comm
    _ ≤ ∑ σ, ‖W σ‖ * ((s.card : ℝ) * s.card * (3/4)) :=
      sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (square s σ χ hc hs) (norm_nonneg _)
    _ = _ := by rw [← sum_mul]; ring

def absorb (W : (I ≃ G) → ℂ) (χ : AddChar G ℂ) (a b : I) (σ : I ≃ G) :=
  W σ * avg (χ (σ a)) (χ (σ b))

omit [Fintype I] [Fintype G] [DecidableEq G] in
lemma stable_next (hW : Stable s W) :
    Stable ((s.erase a).erase b) (absorb W χ a b) := by
  intro x hx y hy σ
  simp only [mem_erase] at hx hy
  simp only [absorb,hW x hx.2.2 y hy.2.2,Equiv.trans_apply,
    Equiv.swap_apply_of_ne_of_ne hx.1.symm hy.1.symm,
    Equiv.swap_apply_of_ne_of_ne hx.2.1.symm hy.2.1.symm]

def total (s : Finset I) (W : (I ≃ G) → ℂ) (f : I → AddChar G ℂ) :=
  ∑ σ : I ≃ G, W σ * ∏ i ∈ s, f i (σ i)

lemma pairing (hW : Stable s W) (ha : a ∈ s) (hb : b ∈ s) (hne : a ≠ b)
    (f : I → AddChar G ℂ) (hf : f b = 1) :
    total s W f = total ((s.erase a).erase b) (absorb W (f a) a b) f := by
  let t := (s.erase a).erase b
  let H := fun σ : I ≃ G => W σ * ∏ i ∈ s, f i (σ i)
  have hb' : b ∈ s.erase a := mem_erase.mpr ⟨hne.symm,hb⟩
  have split (σ : I ≃ G) : H σ = W σ * ((∏ i ∈ t, f i (σ i)) * f a (σ a)) := by
    unfold H t
    rw [← prod_erase_mul _ (fun i => f i (σ i)) ha,
        ← prod_erase_mul _ (fun i => f i (σ i)) hb',hf,AddChar.one_apply,mul_one]
  calc
    _ = ((∑ σ, H σ) + ∑ σ, H ((Equiv.swap a b).trans σ)) / 2 := by
      rw [permute]
      change (∑ σ, H σ) = _
      ring
    _ = _ := by
      rw [← sum_add_distrib, sum_div]
      apply sum_congr rfl
      intro σ _
      have rest : (∏ i ∈ t, f i (((Equiv.swap a b).trans σ) i)) = ∏ i ∈ t, f i (σ i) := by
        apply prod_congr rfl
        intro i hi
        simp only [t,mem_erase] at hi
        rw [Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne hi.2.1 hi.1]
      rw [split,split,rest,hW a ha b hb,Equiv.trans_apply,Equiv.swap_apply_left]
      unfold absorb avg t
      ring

omit [Fintype I] in
lemma shrink {J : Type} [DecidableEq J] (B : I → J) (hne : B a ≠ B b) (j : J) (m : ℕ)
    (h : m+1 ≤ (s.filter fun i => B i = j).card) :
    m ≤ (((s.erase a).erase b).filter fun i => B i = j).card := by
  rw [filter_erase,filter_erase]
  by_cases e : B a = j
  · have g : B b ≠ j := by exact fun l => hne (e.trans l.symm)
    rw [erase_eq_of_notMem (by simp [g])]
    rw [card_erase_eq_ite]
    split <;> omega
  rw [erase_eq_of_notMem (s := s.filter fun i => B i = j) (by simp [e])]
  rw [card_erase_eq_ite]
  split <;> omega

/- Each step removes two positions and absorbs their averaged factor into W. -/
lemma decay {J : Type} [DecidableEq J] (B : I → J) (c : J → AddChar G ℂ)
    (x y : J) (hx : c x ≠ 1) (hy : c y = 1)
    (m : ℕ) (hW : Stable s W) (hsize : 3 * (sᶜ.card + 2*m) + 2*m ≤ s.card)
    (hcard : ∀ j, m ≤ (s.filter fun i => B i = j).card) :
    ‖total s W (fun i => c (B i))‖ ≤ (3/4 : ℝ)^m * ∑ σ, ‖W σ‖ := by
  induction m generalizing s W with
  | zero =>
    rw [pow_zero,one_mul]
    unfold total
    apply le_trans (norm_sum_le _ _)
    apply sum_le_sum
    intro σ _
    simp [norm_prod,AddChar.norm_apply]
  | succ m ih =>
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < _ from (Nat.succ_pos m).trans_le (hcard x))
    obtain ⟨b,hb⟩ := card_pos.mp (show 0 < _ from (Nat.succ_pos m).trans_le (hcard y))
    obtain ⟨ha,ea⟩ := mem_filter.mp ha
    obtain ⟨hb,eb⟩ := mem_filter.mp hb
    have e : B a ≠ B b := by rw [ea,eb]; rintro rfl; contradiction
    have n : a ≠ b := fun t => e (congrArg B t)
    have h' : b ∈ s.erase a := mem_erase.mpr ⟨n.symm,hb⟩
    have k : 3 * (((s.erase a).erase b)ᶜ.card + 2*m) + 2*m ≤ ((s.erase a).erase b).card := by
      rw [card_compl,card_erase_of_mem h',card_erase_of_mem ha]
      rw [card_compl] at hsize
      omega
    rw [pairing hW ha hb n _ (by rw [eb,hy]),ea,pow_succ,mul_assoc]
    apply le_trans (ih (stable_next hW) k (fun j => shrink B e j m (hcard j)))
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simp only [absorb,norm_mul]
    exact step hW ha hb n hx (by omega)

omit [Fintype G] [DecidableEq G] in
lemma grouped {J : Type} [Fintype J] [DecidableEq J]
    (B : I → J) (c : J → AddChar G ℂ) (σ : I ≃ G) :
    (∏ j, c j (∑ i, if B i = j then σ i else 0)) = ∏ i, c (B i) (σ i) := by
  have aux (j : J) (s : Finset I) :
      c j (∑ i ∈ s, if B i = j then σ i else 0) =
      ∏ i ∈ s, if B i = j then c j (σ i) else 1 := by
    induction s using Finset.induction_on with
    | empty => simp [AddChar.map_zero_eq_one]
    | @insert i s hi ih =>
      rw [sum_insert hi,prod_insert hi,AddChar.map_add_eq_mul,ih]
      split <;> simp [AddChar.map_zero_eq_one]
  simp_rw [aux]
  rw [prod_comm]
  simp

end BlockDecay
end
