import Mathlib

open scoped BigOperators Classical Matrix.Norms.L2Operator

noncomputable section

namespace PXP

abbrev Site (L : ℕ) := Fin L
abbrev Configuration (L : ℕ) := Site L → Bool

def next {L : ℕ} (j : Site L) : Site L :=
  ⟨(j.val + 1) % L, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩

def previous {L : ℕ} (j : Site L) : Site L :=
  ⟨(j.val + L - 1) % L, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩

def Blockaded {L : ℕ} (x : Configuration L) : Prop :=
  ∀ j, ¬ (x j = true ∧ x (next j) = true)

abbrev BlockadedConfiguration (L : ℕ) := {x : Configuration L // Blockaded x}
abbrev BlockadedMatrix (L : ℕ) := Matrix (BlockadedConfiguration L) (BlockadedConfiguration L) ℂ

/-- Rows index the output configuration and columns the input configuration. -/
def hPXP (L : ℕ) : BlockadedMatrix L := fun x y =>
  ∑ j : Site L,
    if y.val (previous j) = false ∧ y.val (next j) = false ∧ x.val j ≠ y.val j ∧
        (∀ k, k ≠ j → x.val k = y.val k) then 1 else 0

abbrev LocalConfiguration {L : ℕ} (B : Finset (Site L)) := (↥B) → Bool

abbrev Interaction (L : ℕ) :=
  (B : Finset (Site L)) → Matrix (LocalConfiguration B) (LocalConfiguration B) ℂ

def ringDistance {L : ℕ} (i j : Site L) : ℕ :=
  min (Nat.dist i.val j.val) (L - Nat.dist i.val j.val)

def HasDiameterAtMost {L : ℕ} (B : Finset (Site L)) (r : ℕ) : Prop :=
  ∀ i ∈ B, ∀ j ∈ B, ringDistance i j ≤ r

/-- Extend a local term by the identity on all other sites. -/
def onChain {L : ℕ} {B : Finset (Site L)}
    (term : Matrix (LocalConfiguration B) (LocalConfiguration B) ℂ) :
    Matrix (Configuration L) (Configuration L) ℂ := fun x y =>
  if ∀ j, j ∉ B → x j = y j then term (fun i => x i) (fun i => y i) else 0

def deformation {L : ℕ} (terms : Interaction L) : Matrix (Configuration L) (Configuration L) ℂ :=
  ∑ B : Finset (Site L), onChain (terms B)

def PreservesBlockade {L : ℕ} (A : Matrix (Configuration L) (Configuration L) ℂ) : Prop :=
  ∀ (x : Configuration L) (y : BlockadedConfiguration L), ¬ Blockaded x → A x y.val = 0

def IsAdmissible {L : ℕ} (r : ℕ) (terms : Interaction L) : Prop :=
  (∀ B, (terms B).IsHermitian) ∧
  (∀ B, (B = ∅ ∨ ¬ HasDiameterAtMost B r) → terms B = 0) ∧
  PreservesBlockade (deformation terms)

def parent {L : ℕ} (terms : Interaction L) : BlockadedMatrix L :=
  hPXP L + (deformation terms).submatrix
    (fun x : BlockadedConfiguration L => x.val) (fun y : BlockadedConfiguration L => y.val)

/-- The norm on each support is the operator norm induced by the Euclidean vector norm. -/
def interactionNorm {L : ℕ} (terms : Interaction L) : ℝ :=
  ⨆ j : Site L, ∑ B ∈ (Finset.univ : Finset (Finset (Site L))).filter (fun B => j ∈ B), ‖terms B‖

def neel (L : ℕ) (parity : Fin 2) : BlockadedConfiguration L → ℂ := fun x =>
  if ∀ j : Site L, x.val j = decide (j.val % 2 = parity.val) then 1 else 0

def cyclicSubspace {L : ℕ} (H : BlockadedMatrix L) (v : BlockadedConfiguration L → ℂ) :
    Submodule ℂ (BlockadedConfiguration L → ℂ) :=
  Submodule.span ℂ (Set.range fun k : ℕ => (H ^ k).mulVec v)

def HasExactNeelTower {L : ℕ} (H : BlockadedMatrix L) (minGap : ℝ) : Prop :=
  ∃ (baseEnergy gap : ℝ) (states : Fin (L + 1) → BlockadedConfiguration L → ℂ),
    0 < gap ∧ minGap ≤ gap ∧
    (∀ k, states k ≠ 0 ∧
      H.mulVec (states k) = Complex.ofReal (baseEnergy + (k.val : ℝ) * gap) • states k) ∧
    Submodule.span ℂ (Set.range states) = cyclicSubspace H (neel L 0) ∧
    neel L 1 ∈ cyclicSubspace H (neel L 0)

end PXP


open scoped BigOperators Classical Matrix.Norms.L2Operator

noncomputable section

namespace PXP

variable {L : ℕ}

private theorem next_value (j : Site L) :
    (next j).val = if j.val + 1 = L then 0 else j.val + 1 := by
  by_cases h : j.val + 1 = L
  · simp [next, h]
  · simp [next, h, Nat.mod_eq_of_lt (show j.val + 1 < L by omega)]

private theorem previous_value (j : Site L) :
    (previous j).val = if j.val = 0 then L - 1 else j.val - 1 := by
  have hp := j.isLt
  by_cases h : j.val = 0
  · simp [previous, h, Nat.mod_eq_of_lt (show L - 1 < L by omega)]
  · simp only [previous, h, ite_false]
    rw [show j.val + L - 1 = (j.val - 1) + L by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem previous_next_site (j : Site L) : previous (next j) = j := by
  apply Fin.ext
  have hp := j.isLt
  by_cases h : j.val + 1 = L
  · have he : (next j).val = 0 := by simp [next_value, h]
    simpa [previous_value, he] using (show L - 1 = j.val by omega)
  · have he : (next j).val = j.val + 1 := by simp [next_value, h]
    simp [previous_value, he]

theorem next_previous_site (j : Site L) : next (previous j) = j := by
  apply Fin.ext
  rw [next_value, previous_value]
  have hp := j.isLt
  split_ifs <;> omega

theorem next_injective : Function.Injective (next : Site L → Site L) :=
  Function.LeftInverse.injective previous_next_site

theorem next_ne_self (hL : 2 ≤ L) (j : Site L) : next j ≠ j := by
  intro h
  have he := congrArg Fin.val h
  rw [next_value] at he
  split_ifs at he <;> omega

theorem previous_ne_self (hL : 2 ≤ L) (j : Site L) : previous j ≠ j := by
  intro h
  have he : next (previous j) = next j := congrArg next h
  rw [next_previous_site] at he
  exact next_ne_self hL j he.symm

def canFlip (x : Configuration L) (j : Site L) : Prop :=
  x (previous j) = false ∧ x (next j) = false

def flipAt (x : Configuration L) (j : Site L) : Configuration L :=
  Function.update x j (!x j)

@[simp] theorem flipAt_same (x : Configuration L) (j : Site L) : flipAt x j j = !x j := by
  simp [flipAt]

theorem flipAt_other (x : Configuration L) {j k : Site L} (hk : k ≠ j) :
    flipAt x j k = x k := by
  simp [flipAt, hk]

theorem flipAt_ne (x : Configuration L) (j : Site L) : flipAt x j j ≠ x j := by
  rw [flipAt_same]
  cases x j <;> decide

theorem eq_flipAt_of_difference {x y : Configuration L} {j : Site L}
    (hne : y j ≠ x j) (other : ∀ k, k ≠ j → x k = y k) : y = flipAt x j := by
  funext k
  by_cases hk : k = j
  · subst k
    rw [flipAt_same]
    cases hx : x j <;> cases hy : y j <;> simp_all
  · rw [flipAt_other x hk, other k hk]

theorem flipAt_blockaded (hL : 2 ≤ L) {x : Configuration L} (hx : Blockaded x)
    {j : Site L} (hj : canFlip x j) : Blockaded (flipAt x j) := by
  intro k hk
  by_cases h : k = j
  · subst k
    rw [flipAt_other x (next_ne_self hL j), hj.2] at hk
    simp at hk
  · by_cases h' : next k = j
    · have he : k = previous j := by rw [← h', previous_next_site]
      rw [flipAt_other x h, he, hj.1] at hk
      simp at hk
    · exact hx k (by simpa only [flipAt_other x h, flipAt_other x h'] using hk)

theorem canFlip_congr (hL : 2 ≤ L) {x y : Configuration L} {j : Site L}
    (other : ∀ k, k ≠ j → x k = y k) : canFlip x j ↔ canFlip y j := by
  unfold canFlip
  rw [other _ (previous_ne_self hL j), other _ (next_ne_self hL j)]

@[simp] theorem flipAt_flipAt (x : Configuration L) (j : Site L) :
    flipAt (flipAt x j) j = x := by
  funext k
  by_cases h : k = j
  · subst k
    simp
  · simp [flipAt_other _ h]

theorem canFlip_flipAt (hL : 2 ≤ L) (x : Configuration L) (j : Site L) :
    canFlip (flipAt x j) j ↔ canFlip x j :=
  canFlip_congr hL (fun _ hk => flipAt_other _ hk)

theorem hPXP_from_flipping_row (hL : 2 ≤ L) (x y : BlockadedConfiguration L) :
    hPXP L x y = ∑ j : Site L, if canFlip x.val j ∧ y.val = flipAt x.val j then 1 else 0 := by
  unfold hPXP
  apply Finset.sum_congr rfl
  intro j _
  split_ifs with h hc hc
  · rfl
  · exfalso
    exact hc ⟨(canFlip_congr hL h.2.2.2).mpr ⟨h.1, h.2.1⟩,
      eq_flipAt_of_difference h.2.2.1.symm h.2.2.2⟩
  · exfalso
    have ho : ∀ k, k ≠ j → x.val k = y.val k := by
      intro k hk
      rw [hc.2, flipAt_other x.val hk]
    have hf := (canFlip_congr hL ho).mp hc.1
    have hn : x.val j ≠ y.val j := by
      rw [hc.2]
      exact (flipAt_ne x.val j).symm
    exact h ⟨hf.1, hf.2, hn, ho⟩
  · rfl

theorem hPXP_isHermitian (hL : 2 ≤ L) : (hPXP L).IsHermitian := by
  ext x y
  have hxy (j : Site L) :
      (canFlip y.val j ∧ x.val = flipAt y.val j) ↔
        (canFlip x.val j ∧ y.val = flipAt x.val j) := by
    constructor <;> rintro ⟨hcan, hflip⟩
    · rw [hflip]
      exact ⟨(canFlip_flipAt hL y.val j).mpr hcan, (flipAt_flipAt y.val j).symm⟩
    · rw [hflip]
      exact ⟨(canFlip_flipAt hL x.val j).mpr hcan, (flipAt_flipAt x.val j).symm⟩
  rw [Matrix.conjTranspose_apply, hPXP_from_flipping_row hL y x,
    hPXP_from_flipping_row hL x y, star_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [hxy]
  split <;> simp

def occupied (x : Configuration L) : Finset (Site L) :=
  Finset.univ.filter fun j => x j = true

def possibleAdditions (x : Configuration L) : Finset (Site L) :=
  Finset.univ.filter fun j => canFlip x j ∧ x j = false

theorem possibleAdditions_card_le {x : Configuration L} (hx : Blockaded x) :
    (possibleAdditions x).card + 2 * (occupied x).card ≤ L := by
  classical
  let O := occupied x
  let successors := O.image next
  let A := possibleAdditions x
  have hs : successors.card = O.card := Finset.card_image_of_injective _ next_injective
  have hd : Disjoint O successors := by
    apply Finset.disjoint_left.mpr
    intro j hj hjs
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hjs
    exact hx k ⟨(Finset.mem_filter.mp hk).2, (Finset.mem_filter.mp hj).2⟩
  have ha : Disjoint A (O ∪ successors) := by
    apply Finset.disjoint_left.mpr
    intro j hj hmem
    have hj' := (Finset.mem_filter.mp hj).2
    rcases Finset.mem_union.mp hmem with hO | hS
    · have htrue := (Finset.mem_filter.mp hO).2
      exact Bool.false_ne_true (hj'.2.symm.trans htrue)
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hS
      have hfalse := hj'.1.1
      rw [previous_next_site] at hfalse
      exact Bool.false_ne_true (hfalse.symm.trans (Finset.mem_filter.mp hk).2)
  have hc := Finset.card_le_univ (A ∪ (O ∪ successors))
  rw [Finset.card_union_of_disjoint ha, Finset.card_union_of_disjoint hd, hs,
    Fintype.card_fin] at hc
  change A.card + 2 * O.card ≤ L
  omega

private theorem occupied_flip_add (x : Configuration L) {j : Site L} (hj : x j = false) :
    occupied (flipAt x j) = insert j (occupied x) := by
  ext k
  by_cases h : k = j
  · subst k
    simp [occupied, hj]
  · simp [occupied, h, flipAt_other x h]

private theorem occupied_flip_remove (x : Configuration L) {j : Site L} (hj : x j = true) :
    occupied (flipAt x j) = (occupied x).erase j := by
  ext k
  by_cases h : k = j
  · subst k
    simp [occupied, hj]
  · simp [occupied, h, flipAt_other x h]

def pxpWeight (x : Configuration L) : ℝ :=
  (Real.sqrt 2)⁻¹ ^ (occupied x).card

theorem pxpWeight_pos (x : Configuration L) : 0 < pxpWeight x := by
  unfold pxpWeight
  positivity

private theorem pxpWeight_flip_add (x : Configuration L) {j : Site L} (hj : x j = false) :
    pxpWeight (flipAt x j) = (Real.sqrt 2)⁻¹ * pxpWeight x := by
  unfold pxpWeight
  rw [occupied_flip_add x hj, Finset.card_insert_of_notMem (by simp [occupied, hj]),
    pow_succ, mul_comm]

private theorem pxpWeight_flip_remove (x : Configuration L) {j : Site L} (hj : x j = true) :
    pxpWeight (flipAt x j) = Real.sqrt 2 * pxpWeight x := by
  have hcard : (occupied (flipAt x j)).card + 1 = (occupied x).card := by
    rw [occupied_flip_remove x hj]
    exact Finset.card_erase_add_one (by simp [occupied, hj])
  unfold pxpWeight
  rw [← hcard, pow_succ]
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  field_simp

theorem hPXP_weighted_rows (hL : 2 ≤ L) (x : BlockadedConfiguration L) :
    ∑ y, ‖hPXP L x y‖ * pxpWeight y.val ≤ ((L : ℝ) / Real.sqrt 2) * pxpWeight x.val := by
  classical
  let w := pxpWeight x.val
  let O := occupied x.val
  let A := possibleAdditions x.val
  have hf (j : Site L) :
      ∑ y : BlockadedConfiguration L,
        ‖(if canFlip x.val j ∧ y.val = flipAt x.val j then 1 else 0 : ℂ)‖ * pxpWeight y.val =
        if canFlip x.val j then pxpWeight (flipAt x.val j) else 0 := by
    by_cases h : canFlip x.val j
    · let y₀ : BlockadedConfiguration L := ⟨flipAt x.val j, flipAt_blockaded hL x.property h⟩
      have he (y : BlockadedConfiguration L) : y.val = flipAt x.val j ↔ y = y₀ :=
        ⟨fun hy => Subtype.ext hy, fun hy => congrArg Subtype.val hy⟩
      simp only [h, true_and, he, ite_true, apply_ite, norm_one, norm_zero, ite_mul, one_mul,
        zero_mul, Finset.sum_ite_eq', Finset.mem_univ, y₀]
    · simp [h]
  have hsite (j : Site L) :
      (if canFlip x.val j then pxpWeight (flipAt x.val j) else 0) ≤
        (if j ∈ O then Real.sqrt 2 * w else 0) +
        (if j ∈ A then (Real.sqrt 2)⁻¹ * w else 0) := by
    by_cases h : canFlip x.val j
    · cases he : x.val j with
      | false => simp [A, O, h, he, possibleAdditions, occupied, w, pxpWeight_flip_add x.val he]
      | true => simp [A, O, h, he, possibleAdditions, occupied, w, pxpWeight_flip_remove x.val he]
    · simp only [h, ite_false, A, possibleAdditions, Finset.mem_filter, false_and, and_false,
        add_zero]
      split
      · exact mul_nonneg (Real.sqrt_nonneg _) (pxpWeight_pos x.val).le
      · exact le_rfl
  calc
    _ ≤ ∑ y : BlockadedConfiguration L, ∑ j : Site L,
          ‖(if canFlip x.val j ∧ y.val = flipAt x.val j then 1 else 0 : ℂ)‖ * pxpWeight y.val := by
      apply Finset.sum_le_sum
      intro y _
      rw [hPXP_from_flipping_row hL x y, ← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pxpWeight_pos y.val).le
    _ = ∑ j : Site L, if canFlip x.val j then pxpWeight (flipAt x.val j) else 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => hf j
    _ ≤ ∑ j : Site L, ((if j ∈ O then Real.sqrt 2 * w else 0) +
        (if j ∈ A then (Real.sqrt 2)⁻¹ * w else 0)) :=
      Finset.sum_le_sum fun j _ => hsite j
    _ = (O.card : ℝ) * (Real.sqrt 2 * w) + (A.card : ℝ) * ((Real.sqrt 2)⁻¹ * w) := by
      simp [Finset.sum_add_distrib, nsmul_eq_mul]
    _ ≤ ((L : ℝ) / Real.sqrt 2) * w := by
      have hs : (Real.sqrt 2) ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
      have hpos : 0 < Real.sqrt 2 := by positivity
      have hrel : Real.sqrt 2 = 2 * (Real.sqrt 2)⁻¹ := by field_simp; nlinarith
      have hc : (A.card : ℝ) + 2 * (O.card : ℝ) ≤ L := by
        exact_mod_cast possibleAdditions_card_le x.property
      calc
        _ = ((A.card : ℝ) + 2 * (O.card : ℝ)) * ((Real.sqrt 2)⁻¹ * w) := by
          nth_rw 1 [hrel]
          ring
        _ ≤ (L : ℝ) * ((Real.sqrt 2)⁻¹ * w) :=
          mul_le_mul_of_nonneg_right hc
            (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (pxpWeight_pos x.val).le)
        _ = _ := by rw [div_eq_mul_inv, mul_assoc]

end PXP


open scoped BigOperators Classical Matrix.Norms.L2Operator
open Matrix

noncomputable section

namespace PXP

private theorem norm_identity_le {I : Type*} [Fintype I] :
    ‖(1 : Matrix I I ℂ)‖ ≤ 1 := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM, map_one]
  exact ContinuousLinearMap.norm_id_le

theorem norm_compress_le {I J : Type*} [Fintype I] [Fintype J]
    (e : I ↪ J) (A : Matrix J J ℂ) : ‖A.submatrix e e‖ ≤ ‖A‖ := by
  classical
  let P : Matrix I J ℂ := fun i j => if e i = j then 1 else 0
  have hPadj (i : I) (j : J) : Pᴴ j i = if e i = j then 1 else 0 := by
    rw [Matrix.conjTranspose_apply]
    change star (if e i = j then (1 : ℂ) else 0) = _
    split <;> simp
  have hPP : P * Pᴴ = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp_rw [hPadj]
    simp [P, e.injective.eq_iff, eq_comm]
  have hP : ‖P‖ ≤ 1 := by
    have h := Matrix.l2_opNorm_conjTranspose_mul_self Pᴴ
    rw [Matrix.conjTranspose_conjTranspose, hPP, Matrix.l2_opNorm_conjTranspose] at h
    have hb := norm_identity_le (I := I)
    nlinarith [norm_nonneg P]
  have hR : ‖Pᴴ‖ ≤ 1 := by simpa only [Matrix.l2_opNorm_conjTranspose] using hP
  have hPA (i : I) (j : J) : (P * A) i j = A (e i) j := by
    rw [Matrix.mul_apply]
    simp [P, ite_mul]
  have hEq : A.submatrix e e = (P * A) * Pᴴ := by
    ext i j
    rw [Matrix.submatrix_apply, Matrix.mul_apply]
    simp_rw [hPA, hPadj]
    simp [mul_ite]
  rw [hEq]
  calc
    _ ≤ ‖P * A‖ * ‖Pᴴ‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ ‖P * A‖ := mul_le_of_le_one_right (norm_nonneg _) hR
    _ ≤ ‖P‖ * ‖A‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ ‖A‖ := mul_le_of_le_one_left (norm_nonneg _) hP

private def copies {I J : Type*} (A : Matrix I I ℂ) :
    Matrix (I × J) (I × J) ℂ := fun x y => if x.2 = y.2 then A x.1 y.1 else 0

private theorem norm_copies_le {I J : Type*} [Fintype I] [Fintype J] (A : Matrix I I ℂ) :
    ‖(copies A : Matrix (I × J) (I × J) ℂ)‖ ≤ ‖A‖ := by
  classical
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  let coordinates (j : J) : EuclideanSpace ℂ I := WithLp.toLp 2 fun i => v (i, j)
  have hentry (i : I) (j : J) :
      (copies A *ᵥ WithLp.ofLp v) (i, j) = (A *ᵥ WithLp.ofLp (coordinates j)) i := by
    simp [copies, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, coordinates, ite_mul]
  have hn (j : J) :
      ∑ i, ‖(copies A *ᵥ WithLp.ofLp v) (i, j)‖ ^ 2 ≤
        ‖A‖ ^ 2 * ∑ i, ‖v (i, j)‖ ^ 2 := by
    have h := Matrix.l2_opNorm_mulVec A (coordinates j)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) h 2
    change ‖WithLp.toLp 2 (A *ᵥ WithLp.ofLp (coordinates j))‖ ^ 2 ≤ _ at hsq
    simpa only [mul_pow, EuclideanSpace.norm_sq_eq, WithLp.ofLp_toLp, coordinates, hentry]
      using! hsq
  have hs : ‖Matrix.toEuclideanCLM (n := I × J) (𝕜 := ℂ) (copies A) v‖ ^ 2 ≤
      (‖A‖ * ‖v‖) ^ 2 := by
    change ‖WithLp.toLp 2 (copies A *ᵥ WithLp.ofLp v)‖ ^ 2 ≤ _
    simp only [mul_pow, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ j, ‖A‖ ^ 2 * ∑ i, ‖v (i, j)‖ ^ 2 := Finset.sum_le_sum fun j _ => hn j
      _ = _ := by rw [← Finset.mul_sum, Finset.sum_comm]
  exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hs

private def splitConfig {L : ℕ} (B : Finset (Site L)) :
    Configuration L ↪ LocalConfiguration B × ({j : Site L // j ∉ B} → Bool) where
  toFun x := (fun j => x j.val, fun j => x j.val)
  inj' x y h := by
    funext j
    by_cases hj : j ∈ B
    · exact congrFun (congrArg Prod.fst h) ⟨j, hj⟩
    · exact congrFun (congrArg Prod.snd h) ⟨j, hj⟩

theorem norm_onChain_le {L : ℕ} {B : Finset (Site L)}
    (T : Matrix (LocalConfiguration B) (LocalConfiguration B) ℂ) :
    ‖onChain T‖ ≤ ‖T‖ := by
  classical
  let e := splitConfig B
  have heq : onChain T = (copies T).submatrix e e := by
    ext x y
    have h : (∀ j ∉ B, x j = y j) ↔ (e x).2 = (e y).2 := by
      constructor
      · intro he
        funext j
        exact he j.val j.property
      · intro he j hj
        exact congrFun he ⟨j, hj⟩
    simp only [onChain, Matrix.submatrix_apply, copies, h]
    split_ifs <;> rfl
  rw [heq]
  exact (norm_compress_le e _).trans (norm_copies_le T)

theorem sum_local_norms_le {L : ℕ} (terms : Interaction L) (empty : terms ∅ = 0) :
    ∑ B, ‖terms B‖ ≤ (L : ℝ) * interactionNorm terms := by
  classical
  let atSite (i : Site L) := ∑ B : Finset (Site L), if i ∈ B then ‖terms B‖ else 0
  have heq : interactionNorm terms = ⨆ i, atSite i := by
    simp [interactionNorm, atSite, Finset.sum_filter]
  have hsite (i : Site L) : atSite i ≤ interactionNorm terms := by
    rw [heq]
    exact le_ciSup (Finite.bddAbove_range atSite) i
  calc
    _ ≤ ∑ B : Finset (Site L), ∑ i : Site L, if i ∈ B then ‖terms B‖ else 0 := by
      apply Finset.sum_le_sum
      intro B _
      by_cases hB : B = ∅
      · subst B
        simp [empty]
      · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hB
        have h := Finset.single_le_sum
          (f := fun j : Site L => if j ∈ B then ‖terms B‖ else 0)
          (fun j _ => by split <;> positivity) (Finset.mem_univ i)
        simpa [hi] using h
    _ = ∑ i, atSite i := Finset.sum_comm
    _ ≤ ∑ i : Site L, interactionNorm terms := Finset.sum_le_sum fun i _ => hsite i
    _ = _ := by simp [nsmul_eq_mul]

theorem deformation_norm_le {L : ℕ} (terms : Interaction L) (empty : terms ∅ = 0) :
    ‖deformation terms‖ ≤ (L : ℝ) * interactionNorm terms := calc
  _ ≤ ∑ B, ‖onChain (terms B)‖ := norm_sum_le _ _
  _ ≤ ∑ B, ‖terms B‖ := Finset.sum_le_sum fun B _ => norm_onChain_le (terms B)
  _ ≤ _ := sum_local_norms_le terms empty

theorem sum_overlapping_local_norms_le {L : ℕ} (terms : Interaction L) (S : Finset (Site L)) :
    ∑ B ∈ (Finset.univ : Finset (Finset (Site L))).filter (fun B => ¬ Disjoint B S), ‖terms B‖ ≤
      (S.card : ℝ) * interactionNorm terms := by
  let atSite (i : Site L) := ∑ B : Finset (Site L), if i ∈ B then ‖terms B‖ else 0
  have hsite (i : Site L) : atSite i ≤ interactionNorm terms := by
    rw [show interactionNorm terms = ⨆ j, atSite j from by
      simp [interactionNorm, atSite, Finset.sum_filter]]
    exact le_ciSup (Finite.bddAbove_range atSite) i
  rw [Finset.sum_filter]
  calc
    _ ≤ ∑ B : Finset (Site L), ∑ i ∈ S, if i ∈ B then ‖terms B‖ else 0 := by
      apply Finset.sum_le_sum
      intro B _
      by_cases hB : Disjoint B S
      · rw [ite_eq_right (not_not_intro hB)]
        exact Finset.sum_nonneg fun i _ => by split <;> positivity
      · rw [ite_eq_left hB]
        obtain ⟨i, hiB, hiS⟩ := Finset.not_disjoint_iff.mp hB
        have hi := Finset.single_le_sum
          (f := fun j : Site L => if j ∈ B then ‖terms B‖ else 0)
          (fun j _ => by split <;> positivity) hiS
        simpa only [ite_eq_left hiB] using hi
    _ = ∑ i ∈ S, atSite i := Finset.sum_comm
    _ ≤ ∑ _i ∈ S, interactionNorm terms := Finset.sum_le_sum fun i _ => hsite i
    _ = _ := by simp [nsmul_eq_mul]

end PXP


open scoped Nat

namespace PXPRevival

theorem eigenvalue_bound_of_weighted_rows {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℂ) (w : ι → ℝ) (hw : ∀ i, 0 < w i) (bound : ℝ)
    (row_bound : ∀ i, ∑ j, ‖M i j‖ * w j ≤ bound * w i)
    (v : ι → ℂ) (v_ne : v ≠ 0) (energy : ℂ)
    (eigen : M.mulVec v = energy • v) :
    ‖energy‖ ≤ bound := by
  classical
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra! hz
    exact v_ne (funext hz)
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image (Finset.univ : Finset ι)
    (fun k => ‖v k‖ / w k) ⟨j, Finset.mem_univ j⟩
  let scale := ‖v i‖ / w i
  have hscale : 0 < scale :=
    (div_pos (norm_pos_iff.mpr hj) (hw j)).trans_le (hi j (Finset.mem_univ j))
  have hcoords (k : ι) : ‖v k‖ ≤ scale * w k :=
    (div_le_iff₀ (hw k)).mp (hi k (Finset.mem_univ k))
  have hcoord : scale * w i = ‖v i‖ := div_mul_cancel₀ _ (hw i).ne'
  have hrow : ∑ k, M i k * v k = energy * v i := by
    simpa [Matrix.mulVec, dotProduct] using congrFun eigen i
  have hestimate : ‖energy‖ * ‖v i‖ ≤ bound * ‖v i‖ := calc
    ‖energy‖ * ‖v i‖ = ‖∑ k, M i k * v k‖ := by rw [hrow, norm_mul]
    _ ≤ ∑ k, ‖M i k‖ * ‖v k‖ := by
      simpa only [norm_mul] using
        (norm_sum_le (Finset.univ : Finset ι) (fun k => M i k * v k))
    _ ≤ ∑ k, ‖M i k‖ * (scale * w k) :=
      Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hcoords k) (norm_nonneg _)
    _ = scale * ∑ k, ‖M i k‖ * w k := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    _ ≤ scale * (bound * w i) := mul_le_mul_of_nonneg_left (row_bound i) hscale.le
    _ = bound * ‖v i‖ := by rw [← hcoord]; ring
  exact le_of_mul_le_mul_right hestimate (by rw [← hcoord]; exact mul_pos hscale (hw i))

theorem spacing_ge_one_of_pressure (gap : ℝ)
    (pressure : ∀ s : ℝ, 0 < s → Real.cosh (2 * s) ≤ Real.exp (2 * s * gap)) :
    1 ≤ gap := by
  by_contra! hgap
  have hden : 0 < 2 * (1 - gap) := by linarith
  let s := (Real.log 2 + 1) / (2 * (1 - gap))
  have hs : 0 < s := by
    exact div_pos (by have := Real.log_pos (show (1 : ℝ) < 2 by norm_num); linarith) hden
  have hlower : Real.exp (2 * s - Real.log 2) ≤ Real.cosh (2 * s) := by
    rw [Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.cosh_eq]
    have := Real.exp_pos (-(2 * s))
    linarith
  have hlog := Real.exp_le_exp.mp (hlower.trans (pressure s hs))
  have hid : s * (2 * (1 - gap)) = Real.log 2 + 1 := by
    exact div_mul_cancel₀ _ hden.ne'
  nlinarith

theorem spacing_of_finite_pressure (sites s base gap err : ℝ)
    (hSites : 0 < sites) (hs : 0 < s)
    (hPlus : Real.exp ((s - Real.log 2 / 2) * sites) ≤
      (Real.exp (s * sites * err) * Real.exp (s * (base + sites * gap))) ^ 2)
    (hMinus : Real.exp ((s - Real.log 2 / 2) * sites) ≤
      (Real.exp (s * sites * err) * Real.exp (-s * base)) ^ 2) :
    1 - Real.log 2 / (2 * s) - 2 * err ≤ gap := by
  have hExp (x y : ℝ) : (Real.exp x * Real.exp y) ^ 2 = Real.exp (2 * (x + y)) := by
    rw [← Real.exp_add, pow_two, ← Real.exp_add, two_mul]
  rw [hExp, Real.exp_le_exp] at hPlus hMinus
  have hSum : (s - Real.log 2 / 2) * sites ≤ s * sites * (2 * err + gap) := by
    nlinarith only [hPlus, hMinus]
  have hDiv : s - Real.log 2 / 2 ≤ s * (2 * err + gap) := by
    apply le_of_mul_le_mul_right _ hSites
    convert hSum using 1
    ring
  have hEq : (Real.log 2 / (2 * s)) * s = Real.log 2 / 2 := by
    field_simp [hs.ne']
  apply le_of_mul_le_mul_right _ hs
  calc
    _ = s - Real.log 2 / 2 - (2 * err) * s := by rw [sub_mul, sub_mul, one_mul, hEq]
    _ ≤ gap * s := by nlinarith only [hDiv]

private theorem nearest_integral_sample (x : ℝ) (lo hi : ℕ)
    (hlo : (lo : ℝ) ≤ x + 1 / 2) (hhi : x + 1 / 2 < (hi : ℝ) + 1) :
    ∃ k : ℕ, lo ≤ k ∧ k ≤ hi ∧ -(1 / 2) ≤ x - (k : ℝ) ∧ x - (k : ℝ) ≤ 1 / 2 := by
  let k := ⌊x + (1 / 2 : ℝ)⌋₊
  have hkl : (k : ℝ) ≤ x + 1 / 2 := Nat.floor_le ((Nat.cast_nonneg lo).trans hlo)
  have hku : x + 1 / 2 < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hkb : (k : ℝ) < ((hi + 1 : ℕ) : ℝ) := by push_cast; exact hkl.trans_lt hhi
  exact ⟨k, Nat.le_floor hlo, Nat.le_of_lt_succ (by exact_mod_cast hkb), by linarith, by linarith⟩

theorem nearest_grid_point {t : ℝ} (hlo : 568 / 128 ≤ t) (hhi : t ≤ 805 / 128) :
    ∃ k : ℕ, 568 ≤ k ∧ k ≤ 805 ∧ |t - (k : ℝ) / 128| ≤ 1 / 256 := by
  obtain ⟨k, hklo, hkhi, hl, hh⟩ := nearest_integral_sample (128 * t) 568 805
    (by norm_num; linarith) (by norm_num; linarith)
  exact ⟨k, hklo, hkhi, abs_le.mpr ⟨by linarith, by linarith⟩⟩

theorem nearest_coarse_grid_point {t : ℝ} (hlo : 568 / 128 ≤ t) (hhi : t ≤ 805 / 128) :
    ∃ k : ℕ, 284 ≤ k ∧ k ≤ 403 ∧ |t - (k : ℝ) / 64| ≤ 1 / 128 := by
  obtain ⟨k, hklo, hkhi, hl, hh⟩ := nearest_integral_sample (64 * t) 284 403
    (by norm_num; linarith) (by norm_num; linarith)
  exact ⟨k, hklo, hkhi, abs_le.mpr ⟨by linarith, by linarith⟩⟩

theorem nearest_short_grid_point {t : ℝ} (hlo : 568 / 128 ≤ t) (hhi : t ≤ 805 / 128) :
    ∃ k : ℕ, 213 ≤ k ∧ k ≤ 302 ∧ |t - (k : ℝ) / 48| ≤ 1 / 96 := by
  obtain ⟨k, hklo, hkhi, hl, hh⟩ := nearest_integral_sample (48 * t) 213 302
    (by norm_num; linarith) (by norm_num; linarith)
  exact ⟨k, hklo, hkhi, abs_le.mpr ⟨by linarith, by linarith⟩⟩

theorem time_grid_covers {t : ℝ} (hlo : Real.sqrt 2 * Real.pi ≤ t) (hhi : t ≤ 2 * Real.pi) :
    ∃ k : ℕ, 568 ≤ k ∧ k ≤ 805 ∧ |t - (k : ℝ) / 128| ≤ 1 / 256 := by
  have hsqrt : (14142 / 10000 : ℝ) ≤ Real.sqrt 2 := by
    have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    have hn := Real.sqrt_nonneg (2 : ℝ)
    nlinarith
  apply nearest_grid_point
  ·
    have hprod : (14142 / 10000 : ℝ) * 3.1415 ≤ Real.sqrt 2 * Real.pi :=
      mul_le_mul hsqrt Real.pi_gt_d4.le (by norm_num) (Real.sqrt_nonneg _)
    linarith
  ·
    have := Real.pi_lt_d4
    linarith

theorem duration_in_grid_of_spacing {gap : ℝ} (lo : 1999 / 2000 ≤ gap)
    (hi : gap ≤ 283 / 200) :
    568 / 128 ≤ 2 * Real.pi / gap ∧ 2 * Real.pi / gap ≤ 805 / 128 := by
  have hg : 0 < gap := by linarith
  constructor
  · rw [le_div_iff₀ hg]
    have := Real.pi_gt_d4
    linarith
  · rw [div_le_iff₀ hg]
    have := Real.pi_lt_d4
    linarith

theorem positive_parent_defect_of_pressure
    (gap ε M : ℝ) (hε : 0 ≤ ε) (small : ε ≤ 1 / 100000)
    (pressure_error : 2 * M * ε ≤ 1 / 5000)
    (upper : gap ≤ Real.sqrt 2 + 2 * ε)
    (lower : 1 - Real.log 2 / 8192 - 2 * M * ε ≤ gap)
    (bare parent : ℝ → ℝ)
    (certified : ∀ t, 568 / 128 ≤ t → t ≤ 805 / 128 → 1 / 100 < bare t)
    (comparison : ∀ t, 568 / 128 ≤ t → t ≤ 805 / 128 →
      |parent t - bare t| ≤ 2 * t * 73 * ε) :
    0 < parent (2 * Real.pi / gap) := by
  have hlog2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  have gaplo : 1999 / 2000 ≤ gap := by linarith
  have hsqrt : Real.sqrt 2 ≤ 14143 / 10000 := by
    have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    have hn := Real.sqrt_nonneg (2 : ℝ)
    nlinarith
  have gaphi : gap ≤ 283 / 200 := by linarith
  obtain ⟨htlo, hthi⟩ := duration_in_grid_of_spacing gaplo gaphi
  have hb := certified _ htlo hthi
  have he := (abs_le.mp (comparison _ htlo hthi)).1
  have budget : 2 * (2 * Real.pi / gap) * 73 * ε < 1 / 100 := by
    calc
      _ ≤ 2 * (805 / 128) * 73 * ε := by gcongr
      _ ≤ 2 * (805 / 128) * 73 * (1 / 100000) := by gcongr
      _ < _ := by norm_num
  linarith

theorem cut_boundary_error :
    (2 : ℝ) * (2 * (805 / 128)) ^ 37 / (37 ! : ℕ) < 1 / 100 := by
  norm_num [Nat.factorial]

theorem factorial_bound_of_boundary_recursion (d : ℕ → ℝ → ℝ) (C : ℝ)
    (base : ∀ t, 0 ≤ t → d 0 t ≤ C)
    (integrable : ∀ n t, 0 ≤ t → IntervalIntegrable (d n) MeasureTheory.volume 0 t)
    (step : ∀ n t, 0 ≤ t → d (n + 1) t ≤ 2 * ∫ s in (0 : ℝ)..t, d n s) :
    ∀ n t, 0 ≤ t → d n t ≤ C * (2 * t) ^ n / (n ! : ℕ) := by
  intro n
  induction n with
  | zero =>
    intro t ht
    simpa using base t ht
  | succ n ih =>
    intro t ht
    have hm := intervalIntegral.integral_mono_on ht (integrable n t ht)
      (show IntervalIntegrable (fun s : ℝ => C * (2 * s) ^ n / (n ! : ℕ))
        MeasureTheory.volume 0 t from (by fun_prop : Continuous _).intervalIntegrable _ _)
      (fun s hs => ih s hs.1)
    calc
      d (n + 1) t ≤ 2 * ∫ s in (0 : ℝ)..t, d n s := step n t ht
      _ ≤ 2 * ∫ s in (0 : ℝ)..t, C * (2 * s) ^ n / (n ! : ℕ) :=
        mul_le_mul_of_nonneg_left hm (by norm_num)
      _ = C * (2 * t) ^ (n + 1) / ((n + 1)! : ℕ) := by
        simp_rw [mul_pow, show ∀ s : ℝ, C * (2 ^ n * s ^ n) / (n ! : ℕ) =
          (C * 2 ^ n / (n ! : ℕ)) * s ^ n by intro; ring]
        rw [intervalIntegral.integral_const_mul, integral_pow]
        rw [Nat.factorial_succ]
        push_cast
        have hf : ((n ! : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
        have hn : (n : ℝ) + 1 ≠ 0 := by positivity
        simp [pow_succ]
        field_simp

theorem propagated_vector_error {E : Type*} [SeminormedAddCommGroup E]
    (exactState approximateState : ℕ → E) (step : ℕ → E → E)
    (localError : ℕ → ℝ) (sameStart : exactState 0 = approximateState 0)
    (stepIsometry : ∀ n, Isometry (step n))
    (exactStep : ∀ n, exactState (n + 1) = step n (exactState n))
    (approximateStep : ∀ n,
      dist (step n (approximateState n)) (approximateState (n + 1)) ≤ localError n) :
    ∀ n, dist (exactState n) (approximateState n) ≤ ∑ j ∈ Finset.range n, localError j := by
  intro n
  induction n with
  | zero => simp [sameStart]
  | succ n ih =>
    rw [Finset.sum_range_succ, exactStep]
    calc
      _ ≤ dist (step n (exactState n)) (step n (approximateState n)) +
          dist (step n (approximateState n)) (approximateState (n + 1)) :=
        dist_triangle _ _ _
      _ ≤ _ := by
        rw [(stepIsometry n).dist_eq]
        exact add_le_add ih (approximateStep n)

theorem positive_on_revival_interval
    (f : ℝ → ℝ) (lip : LipschitzWith 1 f)
    (at_grid : ∀ k : ℕ, 568 ≤ k → k ≤ 805 → (1 / 40 : ℝ) ≤ f ((k : ℝ) / 128))
    {t : ℝ} (hlo : Real.sqrt 2 * Real.pi ≤ t) (hhi : t ≤ 2 * Real.pi) :
    (1 / 100 : ℝ) + 1 / 100 < f t := by
  obtain ⟨k, hkl, hku, hdist⟩ := time_grid_covers hlo hhi
  have h := lip.dist_le_mul t ((k : ℝ) / 128)
  simp only [Real.dist_eq, NNReal.coe_one, one_mul] at h
  have hf := at_grid k hkl hku
  have hf' := (abs_le.mp (h.trans hdist)).1
  linarith

end PXPRevival


open scoped InnerProductSpace Nat

namespace PXPRevival

section Revival

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem exp_apply_of_eigenvector (A : E →L[ℂ] E) (v : E) (z : ℂ)
    (eigen : A v = z • v) :
    NormedSpace.exp A v = Complex.exp z • v := by
  have hpow (n : ℕ) : (A ^ n) v = z ^ n • v := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', pow_succ']
      change A ((A ^ n) v) = (z * z ^ n) • v
      rw [ih, map_smul, eigen, smul_smul, mul_comm]
  let eval := ContinuousLinearMap.apply ℂ E v
  let scale := (1 : ℂ →L[ℂ] ℂ).smulRight v
  have ha := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) A).mapL eval
  have hz := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) z).mapL scale
  have terms : (fun n : ℕ => eval ((↑n ! : ℂ)⁻¹ • A ^ n)) =
      fun n : ℕ => scale ((↑n ! : ℂ)⁻¹ • z ^ n) := by
    funext n
    simp [eval, scale, hpow, smul_smul, smul_eq_mul]
  rw [terms] at ha
  rw [Complex.exp_eq_exp_ℂ]
  exact HasSum.unique ha hz

theorem exp_affine_spacing_phase (base gap : ℝ) (hgap : gap ≠ 0) (k : ℕ) :
    Complex.exp (-Complex.I * ((2 * Real.pi / gap : ℝ) : ℂ) *
      ((base + (k : ℝ) * gap : ℝ) : ℂ)) =
    Complex.exp (-Complex.I * ((2 * Real.pi / gap : ℝ) : ℂ) * (base : ℂ)) := by
  have hphase : Complex.exp (-(k * (2 * Real.pi * Complex.I))) = 1 := by
    rw [Complex.exp_neg, Complex.exp_nat_mul_two_pi_mul_I, inv_one]
  have hgapC : (gap : ℂ) ≠ 0 := by exact_mod_cast hgap
  rw [show -Complex.I * ((2 * Real.pi / gap : ℝ) : ℂ) *
        ((base + (k : ℝ) * gap : ℝ) : ℂ) =
      -Complex.I * ((2 * Real.pi / gap : ℝ) : ℂ) * (base : ℂ) -
        (k * (2 * Real.pi * Complex.I)) by push_cast; field_simp; ring,
      sub_eq_add_neg, Complex.exp_add, hphase, mul_one]

theorem exact_revival_of_eigenspan (A : E →L[ℂ] E) (base gap : ℝ) (hgap : gap ≠ 0)
    {m : ℕ} (states : Fin m → E)
    (haveEnergy : ∀ k, A (states k) = ((base + (k.val : ℝ) * gap : ℝ) : ℂ) • states k)
    (x : E) (inSpan : x ∈ Submodule.span ℂ (Set.range states)) :
    (NormedSpace.exp ((-Complex.I * ((2 * Real.pi / gap : ℝ) : ℂ)) • A)) x =
      Complex.exp (-Complex.I * ((2 * Real.pi / gap : ℝ) : ℂ) * (base : ℂ)) • x := by
  let scalar := -Complex.I * ((2 * Real.pi / gap : ℝ) : ℂ)
  let U := NormedSpace.exp (scalar • A)
  let phase := Complex.exp (scalar * (base : ℂ))
  change U x = phase • x
  refine Submodule.span_induction ?_ ?_ ?_ ?_ inSpan
  · rintro _ ⟨k, rfl⟩
    have he : (scalar • A) (states k) =
        (scalar * ((base + (k.val : ℝ) * gap : ℝ) : ℂ)) • states k := by
      simp [haveEnergy, smul_smul]
    rw [show U (states k) = _ from exp_apply_of_eigenvector _ _ _ he]
    exact congrArg (fun z : ℂ => z • states k) (exp_affine_spacing_phase base gap hgap k.val)
  · simp
  · intro a b ha hb ihA ihB
    simp [map_add, smul_add, ihA, ihB]
  · intro a y hy ih
    rw [map_smul, ih, smul_comm]

end Revival

section NormBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
private theorem norm_sq_sum_of_orthogonal {J : Type*} (w : J → E)
    (h : Pairwise fun i j => ⟪w i, w j⟫_ℂ = 0) (s : Finset J) :
    ‖∑ j ∈ s, w j‖ ^ 2 = ∑ j ∈ s, ‖w j‖ ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    have ho : ⟪w j, ∑ i ∈ s, w i⟫_ℂ = 0 := by
      rw [inner_sum]
      exact Finset.sum_eq_zero fun i hi => h (fun e => hj (e.symm ▸ hi))
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    simpa only [← pow_two, ih] using
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ho

theorem exp_norm_of_real_eigenspan {J : Type*} [Fintype J]
    (A : E →L[ℂ] E) (v : J → E) (energy : J → ℝ) (hSym : A.toLinearMap.IsSymmetric)
    (hInj : Function.Injective energy) (hEigen : ∀ j, A (v j) = (energy j : ℂ) • v j)
    (w : E) (hw : w ∈ Submodule.span ℂ (Set.range v)) (t upper : ℝ)
    (hUpper : ∀ j, t * energy j ≤ upper) :
    ‖NormedSpace.exp ((t : ℂ) • A) w‖ ≤ Real.exp upper * ‖w‖ := by
  classical
  have hOrth : Pairwise fun i j => ⟪v i, v j⟫_ℂ = 0 := by
    intro i j hij
    have h := hSym (v i) (v j)
    change ⟪A (v i), v j⟫_ℂ = ⟪v i, A (v j)⟫_ℂ at h
    rw [hEigen, hEigen, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at h
    have hn : ((energy i : ℂ) - (energy j : ℂ)) ≠ 0 := by
      exact sub_ne_zero.mpr (fun he => hij (hInj (Complex.ofReal_injective he)))
    exact (mul_eq_zero.mp (by rw [sub_mul, sub_eq_zero]; exact h)).resolve_left hn
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hw
  let U := NormedSpace.exp ((t : ℂ) • A)
  let q (j : J) := Real.exp (t * energy j)
  have hU (j : J) : U (v j) = (q j : ℂ) • v j := by
    have hA : (((t : ℂ) • A) (v j)) = ((t * energy j : ℝ) : ℂ) • v j := by
      change (t : ℂ) • A (v j) = ((t * energy j : ℝ) : ℂ) • v j
      rw [hEigen, smul_smul, Complex.ofReal_mul]
    change NormedSpace.exp ((t : ℂ) • A) (v j) = (Real.exp (t * energy j) : ℂ) • v j
    rw [exp_apply_of_eigenvector _ _ _ hA, Complex.ofReal_exp]
  have hU' : U w = ∑ j, (q j : ℂ) • (c j • v j) := by
    rw [← hc, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul, hU, smul_comm]
  have hOrthC : Pairwise fun i j => ⟪c i • v i, c j • v j⟫_ℂ = 0 := by
    intro i j hij
    simp only [inner_smul_left, inner_smul_right, hOrth hij, mul_zero]
  have hOrthU : Pairwise fun i j => ⟪(q i : ℂ) • (c i • v i), (q j : ℂ) • (c j • v j)⟫_ℂ = 0 := by
    intro i j hij
    rw [inner_smul_left, inner_smul_right, hOrthC hij, mul_zero, mul_zero]
  apply le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
  change ‖U w‖ ^ 2 ≤ (Real.exp upper * ‖w‖) ^ 2
  rw [hU', ← hc, norm_sq_sum_of_orthogonal _ hOrthU, mul_pow,
    norm_sq_sum_of_orthogonal _ hOrthC, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [norm_smul, Complex.norm_of_nonneg (Real.exp_nonneg _), mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_nonneg _)
    (Real.exp_le_exp.mpr (hUpper j)) 2) (sq_nonneg _)

end NormBounds

end PXPRevival


open Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator

noncomputable section

namespace PXP

theorem hPXP_norm_le {L : ℕ} (hL : 2 ≤ L) :
    ‖hPXP L‖ ≤ (L : ℝ) / Real.sqrt 2 := by
  let H := hPXP L
  let hH := hPXP_isHermitian hL
  have he (i : BlockadedConfiguration L) : ‖(hH.eigenvalues i : ℂ)‖ ≤ (L : ℝ) / Real.sqrt 2 := by
    let v : BlockadedConfiguration L → ℂ := ⇑(hH.eigenvectorBasis i)
    have hv : v ≠ 0 := by
      intro hz
      apply hH.eigenvectorBasis.toBasis.ne_zero i
      ext j
      exact congrFun hz j
    exact PXPRevival.eigenvalue_bound_of_weighted_rows H
      (fun x => pxpWeight x.val) (fun x => pxpWeight_pos x.val)
      _ (hPXP_weighted_rows hL) v hv _ (hH.mulVec_eigenvectorBasis i)
  calc
    ‖hPXP L‖ = ‖Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ))‖ := by
      calc
        _ = ‖Unitary.conjStarAlgAut ℂ _ hH.eigenvectorUnitary
            (Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)))‖ :=
          congrArg (fun B : BlockadedMatrix L => ‖B‖) hH.spectral_theorem
        _ = _ := by
          rw [Unitary.conjStarAlgAut_apply]
          change ‖(↑hH.eigenvectorUnitary : BlockadedMatrix L) *
              Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) *
              (↑(star hH.eigenvectorUnitary) : BlockadedMatrix L)‖ = _
          rw [CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
    _ ≤ _ := by
      rw [Matrix.l2_opNorm_diagonal]
      exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr he

theorem parent_norm_le {L : ℕ} (hL : 2 ≤ L) {r : ℕ} {terms : Interaction L}
    (adm : IsAdmissible r terms) :
    ‖parent terms‖ ≤ (L : ℝ) / Real.sqrt 2 + (L : ℝ) * interactionNorm terms := by
  let e : BlockadedConfiguration L ↪ Configuration L := ⟨Subtype.val, Subtype.val_injective⟩
  have hz : terms ∅ = 0 := adm.2.1 ∅ (Or.inl rfl)
  exact (norm_add_le _ _).trans
    (add_le_add (hPXP_norm_le hL) ((norm_compress_le e _).trans (deformation_norm_le terms hz)))

private theorem matrix_eigenvalue_norm_le {I : Type*} [Fintype I]
    (H : Matrix I I ℂ) (v : I → ℂ) (hv : v ≠ 0) (z : ℂ) (eigen : H.mulVec v = z • v) :
    ‖z‖ ≤ ‖H‖ := by
  classical
  let w : EuclideanSpace ℂ I := (EuclideanSpace.equiv I ℂ).symm v
  have hw : w ≠ 0 := by
    intro h
    exact hv ((EuclideanSpace.equiv I ℂ).symm.injective (by exact h))
  have hh := Matrix.l2_opNorm_mulVec H w
  change ‖(EuclideanSpace.equiv I ℂ).symm (H.mulVec v)‖ ≤ ‖H‖ * ‖w‖ at hh
  rw [eigen] at hh
  have hwz : (EuclideanSpace.equiv I ℂ).symm (z • v) = z • w := rfl
  rw [hwz, norm_smul] at hh
  exact le_of_mul_le_mul_right hh (norm_pos_iff.mpr hw)

theorem tower_spacing_upper {L r : ℕ} (hL : 2 ≤ L) {terms : Interaction L}
    (adm : IsAdmissible r terms) (base gap : ℝ)
    (states : Fin (L + 1) → BlockadedConfiguration L → ℂ)
    (energies : ∀ k, states k ≠ 0 ∧
      (parent terms).mulVec (states k) = ((base + (k.val : ℝ) * gap : ℝ) : ℂ) • states k) :
    gap ≤ Real.sqrt 2 + 2 * interactionNorm terms := by
  let hl := parent_norm_le hL adm
  have bound (k : Fin (L + 1)) :
      |base + (k.val : ℝ) * gap| ≤ (L : ℝ) / Real.sqrt 2 + (L : ℝ) * interactionNorm terms := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using
      (matrix_eigenvalue_norm_le _ _ (energies k).1 _ (energies k).2).trans hl
  have hmin := (abs_le.mp (bound 0)).1
  have hmax := (abs_le.mp (bound (Fin.last L))).2
  simp only [Fin.val_zero, Nat.cast_zero, zero_mul, add_zero] at hmin
  simp only [Fin.val_last] at hmax
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  have hre : 2 / Real.sqrt 2 = Real.sqrt 2 := by
    rw [div_eq_iff hs, ← pow_two, Real.sq_sqrt (by norm_num)]
  have hsize : 0 < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  refine le_of_mul_le_mul_left ?_ hsize
  have hd : 2 * ((L : ℝ) / Real.sqrt 2) = (L : ℝ) * Real.sqrt 2 := by
    calc
      _ = (L : ℝ) * (2 / Real.sqrt 2) := by ring
      _ = _ := by rw [hre]
  rw [mul_add, ← hd]
  linarith

theorem neel_mem_cyclicSubspace {L : ℕ} (H : BlockadedMatrix L) :
    neel L 0 ∈ cyclicSubspace H (neel L 0) := by
  apply Submodule.subset_span
  exact ⟨0, by simp⟩

theorem registered_tower_revives {L : ℕ} (H : BlockadedMatrix L)
    (base gap : ℝ) (hgap : 0 < gap)
    (states : Fin (L + 1) → BlockadedConfiguration L → ℂ)
    (energies : ∀ k,
      H.mulVec (states k) = ((base + (k.val : ℝ) * gap : ℝ) : ℂ) • states k)
    (span_eq : Submodule.span ℂ (Set.range states) = cyclicSubspace H (neel L 0)) :
    NormedSpace.exp ((-Complex.I * ((2 * Real.pi / gap : ℝ) : ℂ)) •
      Matrix.toEuclideanCLM (n := BlockadedConfiguration L) (𝕜 := ℂ) H)
      (WithLp.toLp 2 (neel L 0)) =
      Complex.exp (-Complex.I * ((2 * Real.pi / gap : ℝ) : ℂ) * (base : ℂ)) •
        (WithLp.toLp 2 (neel L 0)) := by
  let e := (WithLp.linearEquiv 2 ℂ (BlockadedConfiguration L → ℂ)).symm
  let A := Matrix.toEuclideanCLM (n := BlockadedConfiguration L) (𝕜 := ℂ) H
  let vectors (k : Fin (L + 1)) := e (states k)
  have he (k) : A (vectors k) =
      ((base + (k.val : ℝ) * gap : ℝ) : ℂ) • vectors k := by
    change e (H.mulVec (states k)) = _
    rw [energies k, map_smul]
  have hm : neel L 0 ∈ Submodule.span ℂ (Set.range states) := by
    rw [span_eq]
    exact neel_mem_cyclicSubspace H
  have hm' : e (neel L 0) ∈ (Submodule.span ℂ (Set.range states)).map e.toLinearMap :=
    Submodule.mem_map_of_mem hm
  have hin : e (neel L 0) ∈ Submodule.span ℂ (Set.range vectors) := by
    rw [Submodule.map_span, ← Set.range_comp'] at hm'
    exact hm'
  exact PXPRevival.exact_revival_of_eigenspan A base gap hgap.ne' vectors he _ hin

end PXP


open Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator

noncomputable section

namespace PXP

def fullFlipTerm {L : ℕ} (j : Site L) : Matrix (Configuration L) (Configuration L) ℂ :=
  fun x y => if canFlip y j ∧ x = flipAt y j then 1 else 0

def fullPXP (L : ℕ) : Matrix (Configuration L) (Configuration L) ℂ :=
  ∑ j : Site L, fullFlipTerm j

theorem fullFlipTerm_isHermitian {L : ℕ} (hL : 2 ≤ L) (j : Site L) :
    (fullFlipTerm j).IsHermitian := by
  ext x y
  have h (x y : Configuration L) (hx : canFlip x j ∧ y = flipAt x j) :
      canFlip y j ∧ x = flipAt y j := by
    rw [hx.2]
    exact ⟨(canFlip_flipAt hL x j).mpr hx.1, (flipAt_flipAt x j).symm⟩
  have hs : (canFlip x j ∧ y = flipAt x j) ↔ (canFlip y j ∧ x = flipAt y j) :=
    ⟨h x y, h y x⟩
  rw [Matrix.conjTranspose_apply]
  simp only [fullFlipTerm, hs]
  split <;> simp

theorem fullPXP_preservesBlockade {L : ℕ} (hL : 2 ≤ L) :
    PreservesBlockade (fullPXP L) := by
  intro x y hx
  rw [fullPXP, Matrix.sum_apply]
  apply Finset.sum_eq_zero
  intro j _
  unfold fullFlipTerm
  split
  · rename_i h
    exfalso
    apply hx
    rw [h.2]
    exact flipAt_blockaded hL y.property h.1
  · rfl

theorem fullPXP_restricts {L : ℕ} (hL : 2 ≤ L) :
    (fullPXP L).submatrix (fun x : BlockadedConfiguration L => x.val)
      (fun x : BlockadedConfiguration L => x.val) = hPXP L := by
  ext x y
  rw [Matrix.submatrix_apply, fullPXP, Matrix.sum_apply, hPXP_from_flipping_row hL x y]
  apply Finset.sum_congr rfl
  intro j _
  have tr (a b : Configuration L) (h : canFlip a j ∧ b = flipAt a j) :
      canFlip b j ∧ a = flipAt b j := by
    rw [h.2]
    exact ⟨(canFlip_flipAt hL a j).mpr h.1, (flipAt_flipAt a j).symm⟩
  simp only [fullFlipTerm, show (canFlip y.val j ∧ x.val = flipAt y.val j) ↔
    (canFlip x.val j ∧ y.val = flipAt x.val j) from ⟨tr _ _, tr _ _⟩]

theorem pow_entry_nonneg {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (hA : ∀ x y, 0 ≤ A x y) (k : ℕ) (x y : I) :
    0 ≤ (A ^ k) x y := by
  classical
  induction k generalizing x y with
  | zero =>
    simp only [pow_zero, Matrix.one_apply]
    split <;> norm_num
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (ih x j) (hA j y)

theorem compress_pow_entry_le {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    (A : Matrix J J ℝ) (e : I ↪ J) (hA : ∀ x y, 0 ≤ A x y) (k : ℕ) (x y : I) :
    (A.submatrix e e ^ k) x y ≤ (A ^ k) (e x) (e y) := by
  classical
  induction k generalizing x y with
  | zero =>
    simp [Matrix.one_apply, e.injective.eq_iff]
  | succ k ih =>
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    calc
      _ ≤ ∑ z : I, (A ^ k) (e x) (e z) * A (e z) (e y) := by
        apply Finset.sum_le_sum
        intro z _
        exact mul_le_mul_of_nonneg_right (ih x z) (hA _ _)
      _ = ∑ j ∈ Finset.univ.map e, (A ^ k) (e x) j * A j (e y) := by
        rw [Finset.sum_map]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun j _ _ => mul_nonneg (pow_entry_nonneg A hA k _ _) (hA _ _))

abbrev EvenSite (L : ℕ) := {j : Site L // j.val % 2 = 0}

def evenSpinEmbed (L : ℕ) : (EvenSite L → Bool) ↪ Configuration L where
  toFun x j := if h : j.val % 2 = 0 then x ⟨j, h⟩ else false
  inj' x y he := by
    funext j
    simpa [j.property] using congrFun he j.val

@[simp] theorem evenSpinEmbed_at_even {L : ℕ} (x : EvenSite L → Bool)
    (j : EvenSite L) : evenSpinEmbed L x j.val = x j := by
  change (if h : j.val.val % 2 = 0 then x ⟨j.val, h⟩ else false) = x j
  simp [j.property]

@[simp] theorem evenSpinEmbed_at_odd {L : ℕ} (x : EvenSite L → Bool)
    (j : Site L) (hj : j.val % 2 ≠ 0) : evenSpinEmbed L x j = false := by
  change (if h : j.val % 2 = 0 then x ⟨j, h⟩ else false) = false
  simp [hj]

theorem even_neighbors_odd {L : ℕ} (hL : Even L) (j : EvenSite L) :
    (next j.val).val % 2 ≠ 0 ∧ (previous j.val).val % 2 ≠ 0 := by
  obtain ⟨m, hm⟩ := hL
  have hj := j.property
  constructor
  · rw [next_value]
    split_ifs <;> omega
  · rw [previous_value]
    split_ifs <;> omega

def cubeFlip {L : ℕ} (x : EvenSite L → Bool) (j : EvenSite L) : EvenSite L → Bool :=
  Function.update x j (!x j)

@[simp] theorem cubeFlip_cubeFlip {L : ℕ} (x : EvenSite L → Bool) (j : EvenSite L) :
    cubeFlip (cubeFlip x j) j = x := by
  funext k
  by_cases h : k = j
  · subst k
    simp [cubeFlip]
  · simp [cubeFlip, h]

theorem evenSpinEmbed_flip {L : ℕ} (x : EvenSite L → Bool) (j : EvenSite L) :
    evenSpinEmbed L (cubeFlip x j) = flipAt (evenSpinEmbed L x) j.val := by
  funext k
  by_cases hk : k = j.val
  · subst k
    simp [cubeFlip]
  · rw [flipAt_other _ hk]
    by_cases he : k.val % 2 = 0
    · let i : EvenSite L := ⟨k, he⟩
      have hi : i ≠ j := fun h => hk (congrArg Subtype.val h)
      change evenSpinEmbed L (cubeFlip x j) i.val = evenSpinEmbed L x i.val
      simp [cubeFlip, hi]
    · simp [he]

private def fullPXPReal (L : ℕ) : Matrix (Configuration L) (Configuration L) ℝ :=
  fun x y => ∑ j : Site L, if canFlip y j ∧ x = flipAt y j then 1 else 0

theorem fullPXPReal_cast (L : ℕ) :
    (fullPXPReal L).map Complex.ofReal = fullPXP L := by
  ext x y
  rw [Matrix.map_apply, fullPXP, Matrix.sum_apply, fullPXPReal, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro j _
  unfold fullFlipTerm
  split <;> simp

theorem fullPXPReal_nonneg (L : ℕ) (x y : Configuration L) :
    0 ≤ fullPXPReal L x y := by
  apply Finset.sum_nonneg
  intro j _
  split <;> norm_num

theorem real_cube_entry {L : ℕ} (hL : Even L) (x y : EvenSite L → Bool) :
    fullPXPReal L (evenSpinEmbed L x) (evenSpinEmbed L y) =
      ∑ j : EvenSite L, if x = cubeFlip y j then 1 else 0 := by
  classical
  let weight (j : Site L) : ℝ := if h : j.val % 2 = 0 then
    if x = cubeFlip y ⟨j, h⟩ then 1 else 0 else 0
  calc
    _ = ∑ j : Site L, weight j := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : j.val % 2 = 0
      · let i : EvenSite L := ⟨j, h⟩
        have ho := even_neighbors_odd hL i
        have hf : canFlip (evenSpinEmbed L y) j :=
          ⟨evenSpinEmbed_at_odd _ _ ho.2, evenSpinEmbed_at_odd _ _ ho.1⟩
        have he : evenSpinEmbed L x = flipAt (evenSpinEmbed L y) j ↔ x = cubeFlip y i := by
          rw [← show evenSpinEmbed L (cubeFlip y i) = flipAt (evenSpinEmbed L y) j from
            evenSpinEmbed_flip y i]
          exact (evenSpinEmbed L).injective.eq_iff
        simp [hf, he, weight, h, i]
      · have hf : evenSpinEmbed L x ≠ flipAt (evenSpinEmbed L y) j := by
          intro he
          have he' := congrFun he j
          simp [h] at he'
        simp [hf, weight, h]
    _ = ∑ j ∈ (Finset.univ : Finset (Site L)).filter (fun j => j.val % 2 = 0), weight j := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro j _
      by_cases he : j.val % 2 = 0 <;> simp [weight, he]
    _ = ∑ j : EvenSite L, weight j.val := by
      exact Finset.sum_subtype (p := fun j : Site L => j.val % 2 = 0)
        ((Finset.univ : Finset (Site L)).filter (fun j => j.val % 2 = 0))
        (fun j => by simp) weight
    _ = _ := by
      exact Finset.sum_congr rfl fun j _ => by simp [weight, j.property]

theorem card_evenSites {L : ℕ} (hL : Even L) : Fintype.card (EvenSite L) = L / 2 := by
  let e : Fin (L / 2) ≃ EvenSite L :=
    { toFun := fun i => ⟨⟨2 * i.val, by have := i.isLt; omega⟩, by
        change (2 * i.val) % 2 = 0
        omega⟩
      invFun := fun j => ⟨j.val.val / 2, by
        have hj := j.val.isLt
        obtain ⟨m, hm⟩ := hL
        omega⟩
      left_inv := by intro i; apply Fin.ext; simp
      right_inv := by
        intro j
        apply Subtype.ext
        apply Fin.ext
        have hj := j.property
        change 2 * (j.val.val / 2) = j.val.val
        omega }
  rw [← Fintype.card_congr e, Fintype.card_fin]

theorem real_cube_row_sum {L : ℕ} (hL : Even L) (x : EvenSite L → Bool) :
    ∑ y : EvenSite L → Bool, fullPXPReal L (evenSpinEmbed L x) (evenSpinEmbed L y) =
      (L / 2 : ℕ) := by
  simp_rw [real_cube_entry hL]
  rw [Finset.sum_comm]
  have h (x y : EvenSite L → Bool) (j : EvenSite L) :
      x = cubeFlip y j ↔ y = cubeFlip x j := by
    constructor <;> intro h <;> rw [h, cubeFlip_cubeFlip]
  calc
    _ = ∑ j : EvenSite L, ∑ y : EvenSite L → Bool, if y = cubeFlip x j then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun y _ =>
        if_congr (h x y j) rfl rfl
    _ = _ := by simp [card_evenSites hL]

theorem real_cube_symmetric {L : ℕ} (hL : Even L) (x y : EvenSite L → Bool) :
    fullPXPReal L (evenSpinEmbed L x) (evenSpinEmbed L y) =
      fullPXPReal L (evenSpinEmbed L y) (evenSpinEmbed L x) := by
  rw [real_cube_entry hL x y, real_cube_entry hL y x]
  apply Finset.sum_congr rfl
  intro j _
  have h : x = cubeFlip y j ↔ y = cubeFlip x j := by
    constructor <;> intro h <;> rw [h, cubeFlip_cubeFlip]
  simp [h]

theorem compress_exp_entry_le {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    (A : Matrix J J ℝ) (e : I ↪ J) (hA : ∀ x y, 0 ≤ A x y)
    (s : ℝ) (hs : 0 ≤ s) (x y : I) :
    (NormedSpace.exp (s • (A.submatrix e e))) x y ≤
      (NormedSpace.exp (s • A)) (e x) (e y) := by
  classical
  let entryI : Matrix I I ℝ →+ ℝ :=
    { toFun := fun B => B x y
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let entryJ : Matrix J J ℝ →+ ℝ :=
    { toFun := fun B => B (e x) (e y)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hi := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (s • (A.submatrix e e))).map
    entryI (continuous_id.matrix_elem x y)
  have hj := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (s • A)).map
    entryJ (continuous_id.matrix_elem (e x) (e y))
  change entryI (NormedSpace.exp (s • (A.submatrix e e))) ≤
    entryJ (NormedSpace.exp (s • A))
  rw [← hi.tsum_eq, ← hj.tsum_eq]
  refine hi.summable.tsum_le_tsum (fun k => ?_) hj.summable
  simp only [entryI, entryJ, smul_pow]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (compress_pow_entry_le A e hA k x y) (pow_nonneg hs k)) (by positivity)

end PXP


open Matrix Set
open scoped Matrix.Norms.L2Operator Classical

noncomputable section

namespace PXP

private def imaginaryFlow {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ) (s : ℝ) :
    Matrix I I ℂ := NormedSpace.exp (s • A)

private theorem imaginaryFlow_inverse {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (s : ℝ) :
    imaginaryFlow A (-s) * imaginaryFlow A s = 1 := by
  rw [imaginaryFlow, imaginaryFlow, neg_smul, ← Matrix.exp_add_of_commute _ _
    (Commute.refl (s • A)).neg_left, neg_add_cancel, NormedSpace.exp_zero]

theorem imaginary_transfer_norm {I : Type*} [Fintype I] [DecidableEq I]
    (H V : Matrix I I ℂ) (s K : ℝ) (hs : 0 ≤ s)
    (hK : ∀ u ∈ Icc (0 : ℝ) s, ‖imaginaryFlow H u * V * imaginaryFlow H (-u)‖ ≤ K) :
    ‖imaginaryFlow H s * imaginaryFlow (-(H + V)) s‖ ≤ Real.exp (K * s) := by
  let F (u : ℝ) := imaginaryFlow H u * imaginaryFlow (-(H + V)) u
  let D (u : ℝ) := -(imaginaryFlow H u * V * imaginaryFlow (-(H + V)) u)
  have hd (u : ℝ) : HasDerivAt F (D u) u := by
    have ha := hasDerivAt_exp_smul_const H u
    have hb := hasDerivAt_exp_smul_const' (-(H + V)) u
    convert! ha.mul hb using 1
    dsimp [imaginaryFlow, F, D]
    noncomm_ring
  have hder (u : ℝ) (hu : u ∈ Ico (0 : ℝ) s) : ‖D u‖ ≤ K * ‖F u‖ + 0 := by
    have he : -D u = (imaginaryFlow H u * V * imaginaryFlow H (-u)) * F u := by
      symm
      calc
        _ = ((imaginaryFlow H u * V) * (imaginaryFlow H (-u) * imaginaryFlow H u)) *
            imaginaryFlow (-(H + V)) u := by dsimp [F]; noncomm_ring
        _ = _ := by rw [imaginaryFlow_inverse, mul_one]; simp [D]
    rw [add_zero, ← norm_neg (D u), he]
    exact (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (hK u ⟨hu.1, hu.2.le⟩) (norm_nonneg _))
  have hinit : ‖F 0‖ ≤ 1 := by
    simp only [F, imaginaryFlow, zero_smul, NormedSpace.exp_zero, one_mul]
    rw [← Matrix.l2_opNorm_toEuclideanCLM, map_one]
    exact ContinuousLinearMap.norm_id_le
  have hbound := norm_le_gronwallBound_of_norm_deriv_right_le
    (fun u _ => (hd u).continuousAt.continuousWithinAt)
    (fun u _ => (hd u).hasDerivWithinAt) hinit hder s ⟨hs, le_rfl⟩
  simpa only [gronwallBound_ε0, sub_zero, one_mul, F] using hbound

theorem imaginary_vector_norm_comparison {I : Type*} [Fintype I] [DecidableEq I]
    (H V : Matrix I I ℂ) (v : EuclideanSpace ℂ I) (s K : ℝ) (hs : 0 ≤ s)
    (hK : ∀ u ∈ Icc (0 : ℝ) s, ‖imaginaryFlow H u * V * imaginaryFlow H (-u)‖ ≤ K) :
    ‖(EuclideanSpace.equiv I ℂ).symm (imaginaryFlow H s *ᵥ v)‖ ≤
      Real.exp (K * s) * ‖(EuclideanSpace.equiv I ℂ).symm (imaginaryFlow (H + V) s *ᵥ v)‖ := by
  let w := (EuclideanSpace.equiv I ℂ).symm (imaginaryFlow (H + V) s *ᵥ v)
  let T := imaginaryFlow H s * imaginaryFlow (-(H + V)) s
  have h := Matrix.l2_opNorm_mulVec T w
  have hx : T *ᵥ w = imaginaryFlow H s *ᵥ v := by
    have hinv : imaginaryFlow (-(H + V)) s * imaginaryFlow (H + V) s = 1 := by
      simpa only [imaginaryFlow, smul_neg, neg_smul] using imaginaryFlow_inverse (H + V) s
    change (imaginaryFlow H s * imaginaryFlow (-(H + V)) s) *ᵥ
      (imaginaryFlow (H + V) s *ᵥ v) = _
    rw [mulVec_mulVec, mul_assoc, hinv, mul_one]
  rw [hx] at h
  exact h.trans (mul_le_mul_of_nonneg_right (imaginary_transfer_norm H V s K hs hK) (norm_nonneg _))

end PXP

/- Local tensor support lemmas reused from Jing-Hong Han's PC-1827 verification. -/

namespace PXPRegion

open scoped Matrix.Norms.L2Operator Kronecker Classical

/-- Compress a matrix to the basis vectors in the image of an embedding. -/
def compressMatrix (e : κ ↪ ι) : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ where
  toFun A := A.submatrix e e
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {ι σ : Type*} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]

abbrev RegionStates (S : Finset ι) (σ : Type*) := ↥S → σ

abbrev ExteriorStates (S : Finset ι) (σ : Type*) := {i : ι // i ∉ S} → σ

/-- Split a product-basis state into its coordinates inside and outside a region. -/
def splitRegion (S : Finset ι) : (ι → σ) ≃ RegionStates S σ × ExteriorStates S σ :=
  Equiv.piEquivPiSubtypeProd (· ∈ S) (fun _ => σ)

/-- Extend a matrix on the region by the identity on the exterior. -/
def regionExtend (S : Finset ι) :
    Matrix (RegionStates S σ) (RegionStates S σ) ℂ →⋆ₐ[ℂ] Matrix (ι → σ) (ι → σ) ℂ where
  toFun A := Matrix.reindexAlgEquiv ℂ ℂ (splitRegion S).symm
    (A ⊗ₖ (1 : Matrix (ExteriorStates S σ) (ExteriorStates S σ) ℂ))
  map_zero' := by rw [Matrix.zero_kronecker, map_zero]
  map_one' := by rw [Matrix.one_kronecker_one, map_one]
  map_add' A B := by rw [Matrix.add_kronecker, map_add]
  map_mul' A B := by rw [← map_mul, ← Matrix.mul_kronecker_mul, one_mul]
  commutes' z := by
    rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_kronecker, Matrix.one_kronecker_one, map_smul, map_one,
      Algebra.algebraMap_eq_smul_one]
  map_star' A := by
    change Matrix.reindex (splitRegion S).symm (splitRegion S).symm
        (A.conjTranspose ⊗ₖ (1 : Matrix (ExteriorStates S σ) (ExteriorStates S σ) ℂ)) =
      (Matrix.reindex (splitRegion S).symm (splitRegion S).symm
        (A ⊗ₖ (1 : Matrix (ExteriorStates S σ) (ExteriorStates S σ) ℂ))).conjTranspose
    rw [Matrix.conjTranspose_reindex, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]

theorem regionExtend_apply (S : Finset ι) (A : Matrix (RegionStates S σ) (RegionStates S σ) ℂ)
    (u v : ι → σ) :
    regionExtend S A u v = A (splitRegion S u).1 (splitRegion S v).1 *
      (if (splitRegion S u).2 = (splitRegion S v).2 then 1 else 0) := by
  change A _ _ * (1 : Matrix (ExteriorStates S σ) (ExteriorStates S σ) ℂ) _ _ = _
  rw [Matrix.one_apply, Equiv.symm_symm]

/-- Include a basis vector on the region with the exterior coordinates held fixed. -/
def regionBasisEmbedding (S : Finset ι) (z : ExteriorStates S σ) : RegionStates S σ ↪ (ι → σ) where
  toFun u := (splitRegion S).symm (u, z)
  inj' := fun _ _ h => congrArg Prod.fst ((splitRegion S).symm.injective h)

omit [Fintype ι] [Fintype σ] [DecidableEq σ] in
@[simp]
theorem splitRegion_regionBasisEmbedding (S : Finset ι) (z : ExteriorStates S σ)
    (u : RegionStates S σ) : splitRegion S (regionBasisEmbedding S z u) = (u, z) :=
  (splitRegion S).apply_symm_apply _

theorem compressMatrix_regionExtend (S : Finset ι) (z : ExteriorStates S σ)
    (A : Matrix (RegionStates S σ) (RegionStates S σ) ℂ) :
    compressMatrix (regionBasisEmbedding S z) (regionExtend S A) = A := by
  ext u v
  change regionExtend S A (regionBasisEmbedding S z u) (regionBasisEmbedding S z v) = A u v
  simp [regionExtend_apply]

theorem regionExtend_injective [Nonempty σ] (S : Finset ι) :
    Function.Injective (regionExtend (σ := σ) S) := by
  intro B C h
  let z : ExteriorStates S σ := Classical.choice inferInstance
  have hComp := congrArg (compressMatrix (regionBasisEmbedding S z)) h
  simpa only [compressMatrix_regionExtend] using hComp

theorem regionExtend_norm [Nonempty σ] (S : Finset ι)
    (A : Matrix (RegionStates S σ) (RegionStates S σ) ℂ) :
    ‖regionExtend S A‖ = ‖A‖ :=
  NonUnitalStarAlgHom.norm_map (regionExtend (σ := σ) S).toNonUnitalStarAlgHom
    (regionExtend_injective S) A

/-- Matrices supported in a region, acting as identity on its exterior. -/
def regionAlgebra (S : Finset ι) : Subalgebra ℂ (Matrix (ι → σ) (ι → σ) ℂ) :=
  (regionExtend (σ := σ) S).toAlgHom.range

theorem mem_regionAlgebra_iff (S : Finset ι) (A : Matrix (ι → σ) (ι → σ) ℂ) :
    A ∈ regionAlgebra S ↔ ∃ B, regionExtend S B = A := Iff.rfl

theorem regionAlgebra_star {S : Finset ι} {A : Matrix (ι → σ) (ι → σ) ℂ}
    (hA : A ∈ regionAlgebra S) : star A ∈ regionAlgebra S := by
  obtain ⟨B, rfl⟩ := (mem_regionAlgebra_iff S A).1 hA
  exact (mem_regionAlgebra_iff S _).2 ⟨star B, map_star (regionExtend S) B⟩

omit [Fintype ι] [Fintype σ] [DecidableEq σ] in
private theorem splitRegion_interior_eq_iff (S : Finset ι) (u v : ι → σ) :
    (splitRegion S u).1 = (splitRegion S v).1 ↔ ∀ i ∈ S, u i = v i :=
  ⟨fun h i hi => congrFun h ⟨i, hi⟩, fun h => funext fun i => h i.val i.property⟩

omit [Fintype ι] [Fintype σ] [DecidableEq σ] in
private theorem splitRegion_exterior_eq_iff (S : Finset ι) (u v : ι → σ) :
    (splitRegion S u).2 = (splitRegion S v).2 ↔ ∀ i ∉ S, u i = v i :=
  ⟨fun h i hi => congrFun h ⟨i, hi⟩, fun h => funext fun i => h i.val i.property⟩

private structure RegionEntries (S : Finset ι) (A : Matrix (ι → σ) (ι → σ) ℂ) : Prop where
  zero_of_exterior_ne :
    ∀ u v, (¬ ∀ i ∉ S, u i = v i) → A u v = 0
  eq_of_region_eq :
    ∀ u v u' v', (∀ i ∈ S, u i = u' i) → (∀ i ∈ S, v i = v' i) →
      (∀ i ∉ S, u i = v i) → (∀ i ∉ S, u' i = v' i) → A u v = A u' v'

private theorem regionEntries_of_mem {S : Finset ι} {A : Matrix (ι → σ) (ι → σ) ℂ}
    (hA : A ∈ regionAlgebra S) : RegionEntries S A := by
  obtain ⟨B, rfl⟩ := (mem_regionAlgebra_iff S A).1 hA
  constructor
  · intro u v h
    rw [regionExtend_apply, ite_eq_right (h ∘ (splitRegion_exterior_eq_iff S u v).1), mul_zero]
  · intro u v u' v' hu hv h h'
    rw [regionExtend_apply, regionExtend_apply,
      (splitRegion_interior_eq_iff S u u').2 hu, (splitRegion_interior_eq_iff S v v').2 hv,
      ite_eq_left ((splitRegion_exterior_eq_iff S u v).2 h),
      ite_eq_left ((splitRegion_exterior_eq_iff S u' v').2 h')]

private theorem mem_of_regionEntries [Nonempty σ] {S : Finset ι} {A : Matrix (ι → σ) (ι → σ) ℂ}
    (hA : RegionEntries S A) : A ∈ regionAlgebra S := by
  let z : ExteriorStates S σ := Classical.choice inferInstance
  refine (mem_regionAlgebra_iff S A).2 ⟨compressMatrix (regionBasisEmbedding S z) A, ?_⟩
  ext u v
  rw [regionExtend_apply]
  by_cases h : (splitRegion S u).2 = (splitRegion S v).2
  · rw [ite_eq_left h, mul_one]
    let u' := regionBasisEmbedding S z (splitRegion S u).1
    let v' := regionBasisEmbedding S z (splitRegion S v).1
    change A u' v' = A u v
    symm
    apply hA.eq_of_region_eq
    · exact (splitRegion_interior_eq_iff S u u').1 (by simp [u'])
    · exact (splitRegion_interior_eq_iff S v v').1 (by simp [v'])
    · exact (splitRegion_exterior_eq_iff S u v).1 h
    · exact (splitRegion_exterior_eq_iff S u' v').1 (by simp [u', v'])
  · rw [ite_eq_right h, mul_zero]
    exact (hA.zero_of_exterior_ne u v (h ∘ (splitRegion_exterior_eq_iff S u v).2)).symm

theorem regionAlgebra_mono [Nonempty σ] {S T : Finset ι} (hST : S ⊆ T) :
    regionAlgebra (σ := σ) S ≤ regionAlgebra T := by
  intro A hA
  have hS := regionEntries_of_mem hA
  apply mem_of_regionEntries
  constructor
  · intro u v h
    exact hS.zero_of_exterior_ne u v (fun hh => h fun i hi => hh i (fun hj => hi (hST hj)))
  · intro u v u' v' hu hv h h'
    have transfer {a b a' b' : ι → σ}
        (ha : ∀ i ∈ T, a i = a' i) (hb : ∀ i ∈ T, b i = b' i)
        (ho : ∀ i ∉ T, a' i = b' i) (hSout : ∀ i ∉ S, a i = b i) :
        ∀ i ∉ S, a' i = b' i := by
      intro i hi
      by_cases hiT : i ∈ T
      · exact (ha i hiT).symm.trans ((hSout i hi).trans (hb i hiT))
      · exact ho i hiT
    by_cases hSame : ∀ i ∉ S, u i = v i
    · exact hS.eq_of_region_eq u v u' v' (fun i hi => hu i (hST hi)) (fun i hi => hv i (hST hi))
        hSame (transfer hu hv h' hSame)
    · rw [hS.zero_of_exterior_ne u v hSame,
        hS.zero_of_exterior_ne u' v' (fun hOther =>
          hSame (transfer (fun i hi => (hu i hi).symm) (fun i hi => (hv i hi).symm) h hOther))]

theorem regionAlgebra_univ [Nonempty σ] (A : Matrix (ι → σ) (ι → σ) ℂ) :
    A ∈ regionAlgebra (Finset.univ : Finset ι) := by
  apply mem_of_regionEntries
  constructor
  · intro u v h
    exact (h fun i hi => (hi (Finset.mem_univ i)).elim).elim
  · intro u v u' v' hu hv _ _
    rw [funext fun i => hu i (Finset.mem_univ i), funext fun i => hv i (Finset.mem_univ i)]

private theorem commute_of_region_compl [Nonempty σ] {S : Finset ι}
    {A B : Matrix (ι → σ) (ι → σ) ℂ} (hA : A ∈ regionAlgebra S) (hB : B ∈ regionAlgebra Sᶜ) :
    Commute A B := by
  obtain ⟨U, rfl⟩ := (mem_regionAlgebra_iff S A).1 hA
  have hEntry := regionEntries_of_mem hB
  let a : RegionStates S σ := Classical.choice inferInstance
  let extend (z : ExteriorStates S σ) := (splitRegion S).symm (a, z)
  have hSplit (z : ExteriorStates S σ) : splitRegion S (extend z) = (a, z) :=
    (splitRegion S).apply_symm_apply _
  let V : Matrix (ExteriorStates S σ) (ExteriorStates S σ) ℂ :=
    fun z w => B (extend z) (extend w)
  let R := Matrix.reindexAlgEquiv ℂ ℂ (splitRegion (σ := σ) S).symm
  have hBForm : B = R ((1 : Matrix (RegionStates S σ) (RegionStates S σ) ℂ) ⊗ₖ V) := by
    symm
    ext u v
    change (1 : Matrix (RegionStates S σ) (RegionStates S σ) ℂ)
      ((splitRegion S).symm.symm u).1 ((splitRegion S).symm.symm v).1 *
      V ((splitRegion S).symm.symm u).2 ((splitRegion S).symm.symm v).2 = B u v
    simp only [Matrix.one_apply, Equiv.symm_symm]
    by_cases h : (splitRegion S u).1 = (splitRegion S v).1
    · rw [ite_eq_left h, one_mul]
      symm
      apply hEntry.eq_of_region_eq
      · intro i hi
        exact congrFun (congrArg Prod.snd (hSplit (splitRegion S u).2)).symm
          ⟨i, Finset.mem_compl.mp hi⟩
      · intro i hi
        exact congrFun (congrArg Prod.snd (hSplit (splitRegion S v).2)).symm
          ⟨i, Finset.mem_compl.mp hi⟩
      · intro i hi
        exact congrFun h ⟨i, Finset.notMem_compl.mp hi⟩
      · intro i hi
        have he : (splitRegion S (extend (splitRegion S u).2)).1 =
            (splitRegion S (extend (splitRegion S v).2)).1 := by rw [hSplit, hSplit]
        exact congrFun he ⟨i, Finset.notMem_compl.mp hi⟩
    · rw [ite_eq_right h, zero_mul]
      symm
      apply hEntry.zero_of_exterior_ne
      intro he
      exact h (funext fun i => he i.val (Finset.notMem_compl.mpr i.property))
  rw [hBForm]
  change Commute (R (U ⊗ₖ (1 : Matrix (ExteriorStates S σ) (ExteriorStates S σ) ℂ)))
    (R ((1 : Matrix (RegionStates S σ) (RegionStates S σ) ℂ) ⊗ₖ V))
  have h : Commute (U ⊗ₖ (1 : Matrix (ExteriorStates S σ) (ExteriorStates S σ) ℂ))
      ((1 : Matrix (RegionStates S σ) (RegionStates S σ) ℂ) ⊗ₖ V) := by
    unfold Commute SemiconjBy
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, mul_one, one_mul, one_mul, mul_one]
  exact h.map R

theorem regionAlgebra_commute_of_disjoint [Nonempty σ] {S T : Finset ι}
    (hDisj : Disjoint S T) {A B : Matrix (ι → σ) (ι → σ) ℂ}
    (hA : A ∈ regionAlgebra S) (hB : B ∈ regionAlgebra T) : Commute A B := by
  refine commute_of_region_compl hA (regionAlgebra_mono ?_ hB)
  exact fun i hi => Finset.mem_compl.mpr (fun hiS => Finset.disjoint_left.mp hDisj hiS hi)

end PXPRegion

namespace PXP

variable {L : ℕ}

noncomputable section

theorem regionExtend_eq_onChain (B : Finset (Site L))
    (T : Matrix (LocalConfiguration B) (LocalConfiguration B) ℂ) :
    PXPRegion.regionExtend B T = onChain T := by
  ext x y
  rw [PXPRegion.regionExtend_apply, onChain]
  have h : (PXPRegion.splitRegion B x).2 = (PXPRegion.splitRegion B y).2 ↔
      ∀ site ∉ B, x site = y site :=
    ⟨fun he site hs => congrFun he ⟨site, hs⟩, fun he => funext fun site => he site site.property⟩
  by_cases he : ∀ site ∉ B, x site = y site
  · simp only [ite_eq_left (h.mpr he), ite_eq_left he, mul_one]
    rfl
  · simp only [ite_eq_right (fun hh => he (h.mp hh)), ite_eq_right he, mul_zero]

theorem onChain_in_region (B : Finset (Site L))
    (T : Matrix (LocalConfiguration B) (LocalConfiguration B) ℂ) :
    onChain T ∈ PXPRegion.regionAlgebra B :=
  (PXPRegion.mem_regionAlgebra_iff B _).mpr ⟨T, regionExtend_eq_onChain B T⟩

def flipSupport (j : Site L) : Finset (Site L) := {previous j, j, next j}

theorem fullFlipTerm_in_region (j : Site L) :
    fullFlipTerm j ∈ PXPRegion.regionAlgebra (flipSupport j) := by
  have hcenter : j ∈ flipSupport j := by simp [flipSupport]
  have hprev : previous j ∈ flipSupport j := by simp [flipSupport]
  have hnext : next j ∈ flipSupport j := by simp [flipSupport]
  apply PXPRegion.mem_of_regionEntries
  constructor
  · intro x y hn
    unfold fullFlipTerm
    split
    · rename_i hx
      exfalso
      apply hn
      intro k hk
      have hkj : k ≠ j := fun h => hk (h ▸ hcenter)
      rw [hx.2, flipAt_other _ hkj]
    · rfl
  · intro x y x' y' hx hy ho ho'
    have transfer {a b a' b' : Configuration L}
        (ha : ∀ k ∈ flipSupport j, a k = a' k)
        (hb : ∀ k ∈ flipSupport j, b k = b' k)
        (ho : ∀ k ∉ flipSupport j, a' k = b' k)
        (he : a = flipAt b j) : a' = flipAt b' j := by
      funext k
      by_cases hk : k = j
      · subst k
        rw [← ha j hcenter, he, flipAt_same, flipAt_same, hb j hcenter]
      · rw [flipAt_other _ hk]
        by_cases hs : k ∈ flipSupport j
        · rw [← ha k hs, ← hb k hs, he, flipAt_other _ hk]
        · exact ho k hs
    have hcan : canFlip y j ↔ canFlip y' j := by
      unfold canFlip
      rw [hy _ hprev, hy _ hnext]
    have hflip : x = flipAt y j ↔ x' = flipAt y' j :=
      ⟨transfer hx hy ho', transfer (fun k hk => (hx k hk).symm)
        (fun k hk => (hy k hk).symm) ho⟩
    simp [fullFlipTerm, hcan, hflip]

end

end PXP


open scoped BigOperators

namespace PXPRevival

def dyadicScale : ℤ := 2 ^ 31

def dyadicRound (z : ℤ) : ℤ :=
  (z + dyadicScale / 2) / dyadicScale

theorem dyadic_round_error_int (z : ℤ) :
    |(dyadicScale * dyadicRound z - z)| ≤ dyadicScale / 2 := by
  let m := dyadicScale / 2
  let r := (z + m) % dyadicScale
  have hp : 0 < dyadicScale := by norm_num [dyadicScale]
  have hm : dyadicScale = 2 * m := by norm_num [m, dyadicScale]
  have h0 : 0 ≤ r := Int.emod_nonneg _ hp.ne'
  have h1 : r < dyadicScale := Int.emod_lt_of_pos _ hp
  have he : r + dyadicScale * dyadicRound z = z + m := Int.emod_add_mul_ediv _ _
  change |dyadicScale * dyadicRound z - z| ≤ m
  rw [abs_le]
  constructor <;> omega

noncomputable def unscaleMatrix {I J : Type*} (A : Matrix I J ℤ) : Matrix I J ℝ :=
  A.map fun a => (a : ℝ) / (dyadicScale : ℝ)

def roundedMatrixProduct {I J K : Type*} [Fintype J]
    (A : Matrix I J ℤ) (B : Matrix J K ℤ) : Matrix I K ℤ :=
  (A * B).map dyadicRound

theorem rounded_product_entry_error {I J K : Type*} [Fintype J]
    (A : Matrix I J ℤ) (B : Matrix J K ℤ) (i : I) (k : K) :
    |(unscaleMatrix (roundedMatrixProduct A B) - unscaleMatrix A * unscaleMatrix B) i k| ≤
      1 / (2 * (dyadicScale : ℝ)) := by
  let d : ℝ := dyadicScale
  have hpos : 0 < d := by norm_num [d, dyadicScale]
  have hm : ((dyadicScale / 2 : ℤ) : ℝ) = d / 2 := by norm_num [d, dyadicScale]
  let z := (A * B) i k
  have hz : |d * (dyadicRound z : ℝ) - (z : ℝ)| ≤ d / 2 := by
    rw [← hm]
    have h : ((|dyadicScale * dyadicRound z - z| : ℤ) : ℝ) ≤ (↑(dyadicScale / 2) : ℝ) :=
      Int.cast_le.mpr (dyadic_round_error_int z)
    simpa only [Int.cast_abs, Int.cast_sub, Int.cast_mul] using h
  have hproduct : (unscaleMatrix A * unscaleMatrix B) i k = (z : ℝ) / d ^ 2 := by
    simp only [Matrix.mul_apply, unscaleMatrix, Matrix.map_apply, z, Int.cast_sum, Int.cast_mul]
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    change (A i j : ℝ) / d * ((B j k : ℝ) / d) = _ / d ^ 2
    ring
  change |(dyadicRound z : ℝ) / d - (unscaleMatrix A * unscaleMatrix B) i k| ≤ 1 / (2 * d)
  rw [hproduct, show (dyadicRound z : ℝ) / d - (z : ℝ) / d ^ 2 =
    (d * (dyadicRound z : ℝ) - (z : ℝ)) / d ^ 2 by field_simp]
  rw [abs_div, abs_of_pos (sq_pos_of_pos hpos)]
  calc
    _ ≤ (d / 2) / d ^ 2 := div_le_div_of_nonneg_right hz (sq_nonneg _)
    _ = _ := by field_simp

theorem rounded_product_squared_frobenius_error {I J K : Type*}
    [Fintype I] [Fintype J] [Fintype K] (A : Matrix I J ℤ) (B : Matrix J K ℤ) :
    ∑ i, ∑ k, ((unscaleMatrix (roundedMatrixProduct A B) - unscaleMatrix A * unscaleMatrix B)
      i k) ^ 2 ≤ (Fintype.card I : ℝ) * (Fintype.card K : ℝ) *
        (1 / (2 * (dyadicScale : ℝ))) ^ 2 := by
  let E := unscaleMatrix (roundedMatrixProduct A B) - unscaleMatrix A * unscaleMatrix B
  let bound : ℝ := 1 / (2 * (dyadicScale : ℝ))
  change ∑ i, ∑ k, (E i k) ^ 2 ≤ _
  calc
    _ ≤ ∑ _ : I, ∑ _ : K, bound ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro k _
      have h : |E i k| ≤ bound := rounded_product_entry_error A B i k
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h 2
    _ = _ := by
      simp [Finset.sum_const, nsmul_eq_mul, bound]
      ring

end PXPRevival


open Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator

namespace PXP

theorem constant_row_sum_pow {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (d : ℝ) (row : ∀ i, ∑ j, A i j = d) (k : ℕ) (i : I) :
    ∑ j, (A ^ k) i j = d ^ k := by
  classical
  induction k with
  | zero => simp [Matrix.one_apply]
  | succ k ih =>
    simp only [pow_succ, Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, row, ← Finset.sum_mul, ih]

theorem constant_row_sum_exp {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (d : ℝ) (row : ∀ i, ∑ j, A i j = d) (s : ℝ) (i : I) :
    ∑ j, (NormedSpace.exp (s • A)) i j = Real.exp (s * d) := by
  classical
  let rowMap : Matrix I I ℝ →+ ℝ :=
    { toFun := fun B => ∑ j, B i j
      map_zero' := by simp
      map_add' := fun _ _ => by simp [Finset.sum_add_distrib] }
  have hc : Continuous rowMap := by
    change Continuous (fun B : Matrix I I ℝ => ∑ j, B i j)
    exact continuous_finsetSum _ fun j _ => continuous_id.matrix_elem i j
  have ha := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (s • A)).map rowMap hc
  have hb := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (s * d)
  have terms : (fun k : ℕ => rowMap ((↑(k.factorial) : ℝ)⁻¹ • (s • A) ^ k)) =
      fun k : ℕ => ((↑(k.factorial) : ℝ)⁻¹ • (s * d) ^ k) := by
    funext k
    change ∑ j, (((↑k.factorial : ℝ)⁻¹ • (s • A) ^ k) : Matrix I I ℝ) i j = _
    simp only [smul_pow, Matrix.smul_apply, smul_eq_mul]
    rw [← Finset.mul_sum, ← Finset.mul_sum, constant_row_sum_pow A d row, mul_pow]
  change HasSum (fun k : ℕ => rowMap ((↑(k.factorial) : ℝ)⁻¹ • (s • A) ^ k))
    (rowMap (NormedSpace.exp (s • A))) at ha
  rw [terms] at ha
  rw [Real.exp_eq_exp_ℝ]
  exact HasSum.unique ha hb

theorem symmetric_constant_row_exp_diagonal_lb {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (A : Matrix I I ℝ) (s d : ℝ) (symmetry : Aᵀ = A) (row : ∀ i, ∑ j, A i j = d)
    (i : I) :
    Real.exp (2 * s * d) / (Fintype.card I : ℝ) ≤ (NormedSpace.exp ((2 * s) • A)) i i := by
  classical
  let E := NormedSpace.exp (s • A)
  have hET : Eᵀ = E := by
    dsimp [E]
    rw [← Matrix.exp_transpose, Matrix.transpose_smul, symmetry]
  have hSym (j : I) : E j i = E i j := by
    exact congrFun (congrFun hET i) j
  have hdiag : (NormedSpace.exp ((2 * s) • A)) i i = ∑ j, (E i j) ^ 2 := by
    rw [show (2 * s) • A = s • A + s • A by rw [two_mul, add_smul],
      Matrix.exp_add_of_commute _ _ (Commute.refl (s • A))]
    change (E * E) i i = _
    simp [Matrix.mul_apply, hSym, pow_two]
  have hc := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset I)) (f := fun j => E i j)
  rw [show ∑ j, E i j = Real.exp (s * d) from constant_row_sum_exp A d row s i,
    Finset.card_univ, ← hdiag] at hc
  have hp : 0 < (Fintype.card I : ℝ) := by positivity
  rw [div_le_iff₀ hp]
  have he : Real.exp (2 * s * d) = Real.exp (s * d) ^ 2 := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  rw [he, mul_comm ((NormedSpace.exp ((2 * s) • A)) i i) (Fintype.card I : ℝ)]
  exact hc

theorem fullPXPReal_pressure {L : ℕ} (hL : Even L) (s : ℝ) (hs : 0 ≤ s) :
    Real.exp (2 * s * ((L / 2 : ℕ) : ℝ)) / (2 : ℝ) ^ (L / 2) ≤
      (NormedSpace.exp ((2 * s) • fullPXPReal L))
        (evenSpinEmbed L (fun _ => true)) (evenSpinEmbed L (fun _ => true)) := by
  let e := evenSpinEmbed L
  let B := (fullPXPReal L).submatrix e e
  have ht : Bᵀ = B := by
    ext x y
    exact real_cube_symmetric hL y x
  have hb := symmetric_constant_row_exp_diagonal_lb B s ((L / 2 : ℕ) : ℝ)
    ht (real_cube_row_sum hL) (fun _ => true)
  have hc : (Fintype.card (EvenSite L → Bool) : ℝ) = (2 : ℝ) ^ (L / 2) := by
    simp [card_evenSites hL]
  rw [hc] at hb
  exact hb.trans (compress_exp_entry_le (fullPXPReal L) e (fullPXPReal_nonneg L)
    (2 * s) (by positivity) (fun _ => true) (fun _ => true))

end PXP


open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section
namespace PXP

variable {I : Type*} [Fintype I] [DecidableEq I]

def matrixFlow (X : Matrix I I ℂ) (t : ℝ) : Matrix I I ℂ :=
  NormedSpace.exp (t • X)

def matrixConjugation (X : Matrix I I ℂ) (t : ℝ) (A : Matrix I I ℂ) : Matrix I I ℂ :=
  matrixFlow X t * A * matrixFlow X (-t)

def operatorCommutator (X A : Matrix I I ℂ) : Matrix I I ℂ :=
  X * A - A * X

omit [DecidableEq I] in
theorem operatorCommutator_sum_left {J : Type*}
    (S : Finset J) (F : J → Matrix I I ℂ) (A : Matrix I I ℂ) :
    operatorCommutator (∑ j ∈ S, F j) A = ∑ j ∈ S, operatorCommutator (F j) A := by
  simp only [operatorCommutator, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]

omit [DecidableEq I] in
theorem operatorCommutator_sum_right {J : Type*}
    (S : Finset J) (F : J → Matrix I I ℂ) (A : Matrix I I ℂ) :
    operatorCommutator A (∑ j ∈ S, F j) = ∑ j ∈ S, operatorCommutator A (F j) := by
  simp only [operatorCommutator, Finset.mul_sum, Finset.sum_mul, Finset.sum_sub_distrib]

theorem operatorCommutator_add_left (A B Z : Matrix I I ℂ) :
    operatorCommutator (A + B) Z = operatorCommutator A Z + operatorCommutator B Z := by
  unfold operatorCommutator
  noncomm_ring

theorem operatorCommutator_sub_left (A B Z : Matrix I I ℂ) :
    operatorCommutator (A - B) Z = operatorCommutator A Z - operatorCommutator B Z := by
  unfold operatorCommutator
  noncomm_ring

omit [DecidableEq I] in
theorem operatorCommutator_neg_left (A Z : Matrix I I ℂ) :
    operatorCommutator (-A) Z = -operatorCommutator A Z := by
  unfold operatorCommutator
  noncomm_ring

omit [DecidableEq I] in
theorem operatorCommutator_smul_left (c : ℂ) (A B : Matrix I I ℂ) :
    operatorCommutator (c • A) B = c • operatorCommutator A B := by
  simp only [operatorCommutator, Matrix.smul_mul, Matrix.mul_smul, smul_sub]

@[simp] theorem matrixFlow_zero (X : Matrix I I ℂ) : matrixFlow X 0 = 1 := by
  simp [matrixFlow]

@[simp] theorem matrixConjugation_zero (X A : Matrix I I ℂ) :
    matrixConjugation X 0 A = A := by
  simp [matrixConjugation]

theorem operatorCommutator_conjugation_self (X A : Matrix I I ℂ) (t : ℝ) :
    operatorCommutator X (matrixConjugation X t A) =
      matrixConjugation X t (operatorCommutator X A) := by
  have h (u : ℝ) : Commute X (matrixFlow X u) := ((Commute.refl X).smul_right u).exp_right
  let E := matrixFlow X t
  let F := matrixFlow X (-t)
  change X * (E * A * F) - (E * A * F) * X = E * (X * A - A * X) * F
  calc
    _ = (X * E) * A * F - E * A * (F * X) := by noncomm_ring
    _ = _ := by
      rw [show X * E = E * X from (h t).eq, show F * X = X * F from (h (-t)).symm.eq]
      noncomm_ring

theorem matrixConjugation_deriv (X A : Matrix I I ℂ) (u : ℝ) :
    HasDerivAt (fun s => matrixConjugation X s A)
      (operatorCommutator X (matrixConjugation X u A)) u := by
  have hf : HasDerivAt (matrixFlow X) (X * matrixFlow X u) u :=
    hasDerivAt_exp_smul_const' X u
  have hb : HasDerivAt (fun s => matrixFlow X (-s)) (-(matrixFlow X (-u) * X)) u := by
    convert! (hasDerivAt_exp_smul_const (𝕂 := ℝ) X (-u)).scomp u
      (hasDerivAt_id u).neg using 1
    simp [matrixFlow]
  convert! (hf.mul_const A).mul hb using 1
  simp only [matrixConjugation, operatorCommutator]
  noncomm_ring

theorem matrixConjugation_bridge_deriv (X Y A : Matrix I I ℂ) (t u : ℝ) :
    HasDerivAt (fun s => matrixConjugation X (t - s) (matrixConjugation Y s A))
      (matrixConjugation X (t - u)
        (operatorCommutator (Y - X) (matrixConjugation Y u A))) u := by
  have hl : HasDerivAt (fun s => matrixFlow X (t - s))
      (-(matrixFlow X (t - u) * X)) u := by
    have hs : HasDerivAt (fun s : ℝ => t - s) (-1) u := by
      simpa using! (hasDerivAt_const u t).sub (hasDerivAt_id u)
    convert! (hasDerivAt_exp_smul_const X (t - u)).scomp u hs using 1
    simp [matrixFlow]
  have hr : HasDerivAt (fun s => matrixFlow X (s - t))
      (X * matrixFlow X (u - t)) u := by
    have hs : HasDerivAt (fun s : ℝ => s - t) 1 u :=
      (hasDerivAt_id u).sub_const t
    convert! (hasDerivAt_exp_smul_const' X (u - t)).scomp u hs using 1
    simp [matrixFlow]
  have he (s : ℝ) : matrixConjugation X (t - s) (matrixConjugation Y s A) =
      matrixFlow X (t - s) * matrixConjugation Y s A * matrixFlow X (s - t) := by
    simp only [matrixConjugation, neg_sub]
  simp_rw [he]
  convert (hl.mul (matrixConjugation_deriv Y A u)).mul hr using 1
  simp only [matrixConjugation, operatorCommutator, neg_sub, Pi.mul_apply]
  noncomm_ring

theorem matrixConjugation_diff_le (X Y A : Matrix I I ℂ) {t : ℝ} (ht : 0 ≤ t)
    (b b' : ℝ → ℝ) (h0 : b 0 = 0)
    (hb : ∀ u, HasDerivAt b (b' u) u)
    (h : ∀ u ∈ Ico (0 : ℝ) t, ‖matrixConjugation X (t - u)
      (operatorCommutator (Y - X) (matrixConjugation Y u A))‖ ≤ b' u) :
    ‖matrixConjugation Y t A - matrixConjugation X t A‖ ≤ b t := by
  let F (u : ℝ) := matrixConjugation X (t - u) (matrixConjugation Y u A) -
    matrixConjugation X t A
  have hf (u : ℝ) := (matrixConjugation_bridge_deriv X Y A t u).sub_const
    (matrixConjugation X t A)
  have ht' : t ∈ Icc (0 : ℝ) t := ⟨ht, le_rfl⟩
  have hbound := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (f := F) (B := b) (B' := b')
    (fun u _ => (hf u).continuousAt.continuousWithinAt)
    (fun u _ => (hf u).hasDerivWithinAt) (by simp [F, h0]) hb h ht'
  simpa only [F, sub_self, matrixConjugation_zero] using hbound

theorem matrixFlow_norm_le (X : Matrix I I ℂ) {t : ℝ} (ht : 0 ≤ t) :
    ‖matrixFlow X t‖ ≤ Real.exp (‖X‖ * t) := by
  have hf (u : ℝ) : HasDerivAt (matrixFlow X) (matrixFlow X u * X) u :=
    hasDerivAt_exp_smul_const X u
  have h0 : ‖matrixFlow X 0‖ ≤ 1 := by
    rw [matrixFlow_zero, ← Matrix.l2_opNorm_toEuclideanCLM, map_one]
    exact ContinuousLinearMap.norm_id_le
  have hder (u : ℝ) (_ : u ∈ Ico (0 : ℝ) t) :
      ‖matrixFlow X u * X‖ ≤ ‖X‖ * ‖matrixFlow X u‖ + 0 := by
    rw [add_zero, mul_comm]
    exact norm_mul_le _ _
  have h := norm_le_gronwallBound_of_norm_deriv_right_le
    (fun u _ => (hf u).continuousAt.continuousWithinAt)
    (fun u _ => (hf u).hasDerivWithinAt) h0 hder t ⟨ht, le_rfl⟩
  simpa only [gronwallBound_ε0, sub_zero, one_mul] using h

theorem matrixConjugation_norm_le (X A : Matrix I I ℂ) {t : ℝ} (ht : 0 ≤ t) :
    ‖matrixConjugation X t A‖ ≤ Real.exp (2 * ‖X‖ * t) * ‖A‖ := by
  have hneg : matrixFlow X (-t) = matrixFlow (-X) t := by
    simp only [matrixFlow, neg_smul, smul_neg]
  have hb : ‖matrixFlow X (-t)‖ ≤ Real.exp (‖X‖ * t) := by
    rw [hneg, ← norm_neg X]
    exact matrixFlow_norm_le (-X) ht
  calc
    _ ≤ (‖matrixFlow X t‖ * ‖A‖) * ‖matrixFlow X (-t)‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
        (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ (Real.exp (‖X‖ * t) * ‖A‖) * Real.exp (‖X‖ * t) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (matrixFlow_norm_le X ht) (norm_nonneg _))
        hb (norm_nonneg _) (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))
    _ = _ := by
      rw [mul_right_comm, ← Real.exp_add]
      congr 2
      ring

theorem matrixConjugation_sub (X A B : Matrix I I ℂ) (t : ℝ) :
    matrixConjugation X t (A - B) =
      matrixConjugation X t A - matrixConjugation X t B := by
  simp only [matrixConjugation, mul_sub, sub_mul]

theorem operatorCommutator_norm_le (A B : Matrix I I ℂ) :
    ‖operatorCommutator A B‖ ≤ (2 * ‖A‖) * ‖B‖ := by
  calc
    _ ≤ ‖A * B‖ + ‖B * A‖ := norm_sub_le _ _
    _ ≤ ‖A‖ * ‖B‖ + ‖B‖ * ‖A‖ :=
      add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ = _ := by ring

theorem matrixFlow_unitary_of_skew (X : Matrix I I ℂ) (hX : star X = -X) (t : ℝ) :
    matrixFlow X t ∈ unitary (Matrix I I ℂ) := by
  have hs : star (t • X) = -(t • X) := by
    rw [star_smul, star_trivial, hX, smul_neg]
  rw [matrixFlow, Unitary.mem_iff, NormedSpace.star_exp, hs,
    ← Matrix.exp_add_of_commute _ _ (Commute.refl (t • X)).neg_left,
    ← Matrix.exp_add_of_commute _ _ (Commute.refl (t • X)).neg_right]
  simp

theorem matrixConjugation_contractive [Nonempty I] (X A : Matrix I I ℂ)
    (hX : star X = -X) (t : ℝ) : ‖matrixConjugation X t A‖ ≤ ‖A‖ := by
  calc
    _ ≤ (‖matrixFlow X t‖ * ‖A‖) * ‖matrixFlow X (-t)‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
        (norm_mul_le _ _) (norm_nonneg _))
    _ = _ := by
      rw [CStarRing.norm_of_mem_unitary (matrixFlow_unitary_of_skew X hX t),
        CStarRing.norm_of_mem_unitary (matrixFlow_unitary_of_skew X hX (-t))]
      simp

theorem matrixConjugation_exp_mem {S : Subalgebra ℂ (Matrix I I ℂ)}
    (X A : Matrix I I ℂ) (hx : X ∈ S) (ha : A ∈ S) (t : ℝ) :
    matrixConjugation X t A ∈ S := by
  have hc : IsClosed (S : Set (Matrix I I ℂ)) := S.toSubmodule.closed_of_finiteDimensional
  have he (u : ℝ) : matrixFlow X u ∈ S := by
    apply NormedSpace.exp_mem (R := ℂ) hc
    exact S.smul_mem hx (u : ℂ)
  exact S.mul_mem (S.mul_mem (he t) ha) (he (-t))

theorem commute_matrixConjugation {B X A : Matrix I I ℂ}
    (hx : Commute B X) (ha : Commute B A) (t : ℝ) :
    Commute B (matrixConjugation X t A) := by
  have he (u : ℝ) : Commute B (matrixFlow X u) := (hx.smul_right u).exp_right
  exact ((he t).mul_right ha).mul_right (he (-t))

theorem boundary_commutator_le (B Y Z A : Matrix I I ℂ)
    (hZ : Commute B Z) (hA : Commute B A) (u : ℝ) :
    ‖operatorCommutator B (matrixConjugation Y u A)‖ ≤
      (2 * ‖B‖) * ‖matrixConjugation Y u A - matrixConjugation Z u A‖ := by
  have h := (commute_matrixConjugation hZ hA u).eq
  have hdiff : operatorCommutator B
      (matrixConjugation Y u A - matrixConjugation Z u A) =
      operatorCommutator B (matrixConjugation Y u A) := by
    simp only [operatorCommutator, mul_sub, sub_mul, h]
    abel
  rw [← hdiff]
  exact operatorCommutator_norm_le _ _

theorem hasDerivAt_factorial_bound (n : ℕ) (C u : ℝ) :
    HasDerivAt (fun v => C * (2 * v) ^ (n + 1) / ((n + 1)! : ℕ))
      (2 * C * (2 * u) ^ n / (n ! : ℕ)) u := by
  have hu : HasDerivAt (fun v : ℝ => 2 * v) 2 u := by
    simpa using (hasDerivAt_id u).const_mul 2
  convert (((hu.pow (n + 1)).const_mul C).div_const ((n + 1)! : ℕ)) using 1
  rw [Nat.factorial_succ]
  push_cast
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  have hf : ((n ! : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  field_simp

theorem matrixConjugation_diff_le_factorial [Nonempty I]
    (X Y A : Matrix I I ℂ) (hX : star X = -X) {t : ℝ} (ht : 0 ≤ t)
    (n : ℕ) (C : ℝ)
    (h : ∀ u ∈ Ico (0 : ℝ) t,
      ‖operatorCommutator (Y - X) (matrixConjugation Y u A)‖ ≤
        2 * C * (2 * u) ^ n / (n ! : ℕ)) :
    ‖matrixConjugation Y t A - matrixConjugation X t A‖ ≤
      C * (2 * t) ^ (n + 1) / ((n + 1)! : ℕ) := by
  refine matrixConjugation_diff_le X Y A ht
    (fun u => C * (2 * u) ^ (n + 1) / ((n + 1)! : ℕ))
    (fun u => 2 * C * (2 * u) ^ n / (n ! : ℕ)) (by simp) (hasDerivAt_factorial_bound n C) ?_
  intro u hu
  exact (matrixConjugation_contractive X _ hX _).trans (h u hu)

theorem matrixConjugation_boundary_chain [Nonempty I]
    (G B : ℕ → Matrix I I ℂ) (A : Matrix I I ℂ)
    (hskew : ∀ n, star (G n) = -G n) (hdiff : ∀ n, G n - G (n + 1) = B n)
    (hB : ∀ n, ‖B n‖ ≤ 1) (hcomm : ∀ n, Commute (B (n + 1)) (G n))
    (hA : ∀ n, Commute (B (n + 1)) A) :
    ∀ n t, 0 ≤ t → ‖matrixConjugation (G n) t A - matrixConjugation (G (n + 1)) t A‖ ≤
      ‖A‖ * (2 * t) ^ (n + 1) / ((n + 1)! : ℕ) := by
  intro n
  induction n with
  | zero =>
    intro t ht
    apply matrixConjugation_diff_le_factorial (G 1) (G 0) A (hskew 1) ht 0
    intro u _
    rw [hdiff 0]
    simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
    calc
      _ ≤ (2 * ‖B 0‖) * ‖matrixConjugation (G 0) u A‖ := operatorCommutator_norm_le _ _
      _ ≤ 2 * ‖A‖ := by
        have hx := matrixConjugation_contractive (G 0) A (hskew 0) u
        calc
          _ ≤ (2 * 1) * ‖A‖ := by gcongr; exact hB 0
          _ = _ := by ring
  | succ n ih =>
    intro t ht
    apply matrixConjugation_diff_le_factorial (G (n + 2)) (G (n + 1)) A
      (hskew (n + 2)) ht (n + 1)
    intro u hu
    rw [hdiff (n + 1)]
    calc
      _ ≤ (2 * ‖B (n + 1)‖) *
          ‖matrixConjugation (G (n + 1)) u A - matrixConjugation (G n) u A‖ :=
        boundary_commutator_le _ _ _ _ (hcomm n) (hA n) u
      _ ≤ 2 * (‖A‖ * (2 * u) ^ (n + 1) / ((n + 1)! : ℕ)) := by
        rw [norm_sub_rev]
        calc
          _ ≤ (2 * 1) * (‖A‖ * (2 * u) ^ (n + 1) / ((n + 1)! : ℕ)) := by
            gcongr
            · exact hB (n + 1)
            · exact ih u hu.1
          _ = _ := by ring
      _ = _ := by ring

end PXP


open Matrix
open scoped Classical Matrix.Norms.L2Operator

noncomputable section
namespace PXP

variable {L : ℕ}

private theorem mul_fullFlipTerm_entry
    (A : Matrix (Configuration L) (Configuration L) ℂ) (j : Site L)
    (x y : Configuration L) :
    (A * fullFlipTerm j) x y = if canFlip y j then A x (flipAt y j) else 0 := by
  rw [Matrix.mul_apply]
  by_cases h : canFlip y j
  · rw [ite_eq_left h, Finset.sum_eq_single (flipAt y j)]
    · simp [fullFlipTerm, h]
    · intro z _ hz
      simp [fullFlipTerm, hz]
    · simp
  · simp [fullFlipTerm, h]

theorem fullFlipTerm_commute {i j : Site L} (hij : i ≠ j)
    (hip : i ≠ previous j) (hin : i ≠ next j)
    (hjp : j ≠ previous i) (hjn : j ≠ next i) :
    Commute (fullFlipTerm i) (fullFlipTerm j) := by
  unfold Commute SemiconjBy
  ext x y
  have hc {a b : Site L} (hp : previous a ≠ b) (hn : next a ≠ b) :
      canFlip (flipAt y b) a ↔ canFlip y a := by
    simp only [canFlip, flipAt_other y hp, flipAt_other y hn]
  have hf : flipAt (flipAt y j) i = flipAt (flipAt y i) j := by
    funext k
    by_cases hi : k = i
    · subst k
      simp only [flipAt_same, flipAt_other _ hij]
    · by_cases hj : k = j
      · subst k
        simp only [flipAt_same, flipAt_other _ hij.symm]
      · simp only [flipAt_other _ hi, flipAt_other _ hj]
  simp only [mul_fullFlipTerm_entry, fullFlipTerm,
    hc hjp.symm hjn.symm, hc hip.symm hin.symm, hf]
  by_cases hi : canFlip y i <;> by_cases hj : canFlip y j <;> simp [hi, hj]

theorem fullFlipTerm_commute_of_nonNeighbor {i j : Site L} (hij : i ≠ j)
    (hip : i ≠ previous j) (hin : i ≠ next j) :
    Commute (fullFlipTerm i) (fullFlipTerm j) := by
  refine fullFlipTerm_commute hij hip hin ?_ ?_
  · intro h
    exact hin (by rw [h, next_previous_site])
  · intro h
    exact hip (by rw [h, previous_next_site])

def flippableDiagonal (j : Site L) : Matrix (Configuration L) (Configuration L) ℂ :=
  Matrix.diagonal fun y => if canFlip y j then 1 else 0

theorem fullFlipTerm_mul_self (hL : 2 ≤ L) (j : Site L) :
    fullFlipTerm j * fullFlipTerm j = flippableDiagonal j := by
  ext x y
  rw [mul_fullFlipTerm_entry, flippableDiagonal, Matrix.diagonal_apply]
  simp only [fullFlipTerm, (canFlip_flipAt hL y j), flipAt_flipAt]
  by_cases h : x = y
  · subst x
    by_cases hy : canFlip y j <;> simp [hy]
  · simp [h]

theorem fullFlipTerm_mul_flippableDiagonal (j : Site L) :
    fullFlipTerm j * flippableDiagonal j = fullFlipTerm j := by
  ext x y
  rw [flippableDiagonal, Matrix.mul_diagonal]
  unfold fullFlipTerm
  split
  · rename_i h
    simp [h.1]
  · simp

theorem fullFlipTerm_norm_le (hL : 2 ≤ L) (j : Site L) : ‖fullFlipTerm j‖ ≤ 1 := by
  have hn : ‖(fullFlipTerm j)ᴴ * fullFlipTerm j‖ ≤ 1 := by
    rw [(fullFlipTerm_isHermitian hL j).eq, fullFlipTerm_mul_self hL j, flippableDiagonal,
      Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun y => by
      split <;> simp
  rw [Matrix.l2_opNorm_conjTranspose_mul_self] at hn
  nlinarith [norm_nonneg (fullFlipTerm j)]

def siteVacancy (j : Site L) : Matrix (Configuration L) (Configuration L) ℂ :=
  Matrix.diagonal fun x => if x j = false then 1 else 0

theorem siteVacancy_norm_le (j : Site L) : ‖siteVacancy j‖ ≤ 1 := by
  rw [siteVacancy, Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun y => by
    split <;> simp

theorem fullFlipTerm_siteVacancy_commute {i j : Site L} (hij : i ≠ j) :
    Commute (fullFlipTerm i) (siteVacancy j) := by
  unfold Commute SemiconjBy
  ext x y
  rw [siteVacancy, Matrix.mul_diagonal, Matrix.diagonal_mul]
  unfold fullFlipTerm
  split
  · rename_i h
    simp only [h.2, flipAt_other y hij.symm, one_mul, mul_one]
  · simp

theorem fullFlipTerm_siteVacancy_commutator_norm_le (j : Site L) :
    ‖operatorCommutator (fullFlipTerm j) (siteVacancy j)‖ ≤ 1 := by
  let C := operatorCommutator (fullFlipTerm j) (siteVacancy j)
  let w (x : Configuration L) : ℂ := if x j = false then 1 else 0
  let d (x : Configuration L) : ℂ := if canFlip x j then 1 else 0
  have hC (x y : Configuration L) : C x y =
      if canFlip y j ∧ x = flipAt y j then w y - w x else 0 := by
    dsimp only [C, operatorCommutator, Matrix.sub_apply, siteVacancy]
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    unfold fullFlipTerm
    split <;> simp [w]
  have hd : Cᴴ * C = Matrix.diagonal d := by
    ext x y
    rw [Matrix.mul_apply, Matrix.diagonal_apply]
    by_cases hy : canFlip y j
    · rw [Finset.sum_eq_single (flipAt y j)]
      · rw [Matrix.conjTranspose_apply, hC (flipAt y j) x, hC (flipAt y j) y]
        by_cases heq : x = y
        · subst x
          simp only [d, hy, true_and, eq_self, ite_true, w, flipAt_same]
          cases y j <;> norm_num
        · have hz : flipAt y j ≠ flipAt x j := by
            intro he
            have hhh := congrArg (fun z => flipAt z j) he
            rw [flipAt_flipAt, flipAt_flipAt] at hhh
            exact heq hhh.symm
          simp [heq, hz]
      · intro z _ hz
        simp [hC, hz]
      · simp
    · have hzero (z : Configuration L) : C z y = 0 := by simp [hC, hy]
      simp_rw [hzero, mul_zero, Finset.sum_const_zero]
      by_cases hxy : x = y
      · subst x
        simp [d, hy]
      · simp [hxy]
  have hn : ‖Cᴴ * C‖ ≤ 1 := by
    rw [hd, Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun y => by
      dsimp [d]
      split <;> simp
  rw [Matrix.l2_opNorm_conjTranspose_mul_self] at hn
  nlinarith [norm_nonneg C]

end PXP


open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section
namespace PXP

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- A locality bound from a sequence of cut Hamiltonians. A boundary commutator increases
the support radius by at most two and has norm bounded by the total boundary strength. -/
theorem local_conjugation_bound (H : Matrix I I ℂ)
    (Y : ℕ → Matrix I I ℂ) (supported : ℕ → Matrix I I ℂ → Prop) (N : ℕ)
    (T C : ℝ) (hC : 0 ≤ C) (hH : ‖H‖ ≤ 2 * (N : ℝ) + 1)
    (hY : ∀ n ≤ N, ‖Y n‖ ≤ 2 * (n : ℝ) + 1)
    (hboundary : ∀ n < N, ∀ A, supported n A → ∀ u ∈ Icc (0 : ℝ) T,
      let B := matrixConjugation (Y n) u A
      let D := operatorCommutator (Y n - H) B
      supported (min N (n + 2)) D ∧ ‖D‖ ≤ C * ‖B‖) :
    ∀ n ≤ N, ∀ A, supported n A → ∀ t ∈ Icc (0 : ℝ) T,
      ‖matrixConjugation H t A‖ ≤ Real.exp ((4 * (n : ℝ) + 2 + C * Real.exp (8 * T)) * t) * ‖A‖ := by
  let K := C * Real.exp (8 * T)
  let R (n : ℕ) : ℝ := 4 * (n : ℝ) + 2
  have hK : 0 ≤ K := mul_nonneg hC (Real.exp_nonneg _)
  suffices h : ∀ (d n : ℕ), N - n = d → n ≤ N → ∀ A, supported n A →
      ∀ t ∈ Icc (0 : ℝ) T, ‖matrixConjugation H t A‖ ≤ Real.exp ((R n + K) * t) * ‖A‖ by
    intro n hn A ha t ht
    exact h (N - n) n rfl hn A ha t ht
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro n hd hn A ha t ht
    have ht0 := ht.1
    by_cases heq : n = N
    · subst n
      refine (matrixConjugation_norm_le H A ht0).trans ?_
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      rw [Real.exp_le_exp]
      exact mul_le_mul_of_nonneg_right (by dsimp [R]; linarith) ht0
    have hnN : n < N := lt_of_le_of_ne hn heq
    let m := min N (n + 2)
    have hmn : n < m := by dsimp [m]; omega
    have hmN : m ≤ N := min_le_left _ _
    have hmd : N - m < d := by omega
    have hR : R m ≤ R n + 8 := by
      have hm : m ≤ n + 2 := min_le_right _ _
      have hm' : (m : ℝ) ≤ (n : ℝ) + 2 := by exact_mod_cast hm
      dsimp [R]
      linarith
    have hcut (u : ℝ) (hu : 0 ≤ u) :
        ‖matrixConjugation (Y n) u A‖ ≤ Real.exp (R n * u) * ‖A‖ := by
      refine (matrixConjugation_norm_le (Y n) A hu).trans ?_
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      rw [Real.exp_le_exp]
      have hy := hY n hn
      exact mul_le_mul_of_nonneg_right (by dsimp [R]; linarith) hu
    let b (u : ℝ) := Real.exp (R n * t) * (Real.exp (K * t) - Real.exp (K * (t - u))) * ‖A‖
    let b' (u : ℝ) := Real.exp (R n * t) * (K * Real.exp (K * (t - u))) * ‖A‖
    have hb (u : ℝ) : HasDerivAt b (b' u) u := by
      have hu : HasDerivAt (fun v : ℝ => t - v) (-1 : ℝ) u := by
        simpa using! (hasDerivAt_const u t).sub (hasDerivAt_id u)
      have he := (hu.const_mul K).exp
      have hd := ((hasDerivAt_const u (Real.exp (K * t))).sub he).const_mul (Real.exp (R n * t))
      convert hd.mul_const ‖A‖ using 1
      dsimp [b']
      ring
    have hdiff : ‖matrixConjugation (Y n) t A - matrixConjugation H t A‖ ≤ b t := by
      refine matrixConjugation_diff_le H (Y n) A ht0 b b' (by simp [b]) hb ?_
      intro u hu
      let D := operatorCommutator (Y n - H) (matrixConjugation (Y n) u A)
      let v := t - u
      have hv0 : 0 ≤ v := sub_nonneg.mpr hu.2.le
      have hvT : v ≤ T := by dsimp [v]; linarith [hu.1, ht.2]
      obtain ⟨hD, hDn⟩ := hboundary n hnN A ha u ⟨hu.1, hu.2.le.trans ht.2⟩
      have hfactor : Real.exp ((R m + K) * v) * Real.exp (R n * u) ≤
          Real.exp (8 * T) * (Real.exp (R n * t) * Real.exp (K * v)) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
        have hR' := mul_le_mul_of_nonneg_right hR hv0
        dsimp [v] at hR' ⊢
        dsimp [v] at hvT
        nlinarith
      calc
        ‖matrixConjugation H v D‖ ≤ Real.exp ((R m + K) * v) * ‖D‖ :=
          ih (N - m) hmd m rfl hmN D hD v ⟨hv0, hvT⟩
        _ ≤ Real.exp ((R m + K) * v) * (C * (Real.exp (R n * u) * ‖A‖)) :=
          mul_le_mul_of_nonneg_left
            (hDn.trans (mul_le_mul_of_nonneg_left (hcut u hu.1) hC))
            (Real.exp_nonneg _)
        _ = C * (Real.exp ((R m + K) * v) * Real.exp (R n * u)) * ‖A‖ := by ring
        _ ≤ C * (Real.exp (8 * T) * (Real.exp (R n * t) * Real.exp (K * v))) * ‖A‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfactor hC) (norm_nonneg _)
        _ = b' u := by dsimp [b', K, v]; ring
    calc
      ‖matrixConjugation H t A‖ ≤
          ‖matrixConjugation (Y n) t A‖ +
            ‖matrixConjugation (Y n) t A - matrixConjugation H t A‖ := by
        rw [norm_sub_rev]
        exact norm_le_insert' _ _
      _ ≤ Real.exp (R n * t) * ‖A‖ + b t :=
        add_le_add (hcut t ht0) hdiff
      _ = _ := by
        simp only [b, sub_self, mul_zero, Real.exp_zero, add_mul, Real.exp_add]
        ring

end PXP


open scoped Classical

namespace PXP

variable {L : ℕ}

def shiftSite (j : Site L) (k : ℤ) : Site L :=
  ⟨(((j.val : ℤ) + k) % (L : ℤ)).toNat, by
    have hL : (0 : ℤ) < L := by exact_mod_cast Nat.zero_lt_of_lt j.isLt
    have hm := Int.emod_lt_of_pos ((j.val : ℤ) + k) hL
    have hz := Int.emod_nonneg ((j.val : ℤ) + k) (ne_of_gt hL)
    omega⟩

theorem shiftSite_value (j : Site L) (k : ℤ) :
    ((shiftSite j k).val : ℤ) = ((j.val : ℤ) + k) % (L : ℤ) := by
  apply Int.toNat_of_nonneg
  exact Int.emod_nonneg _ (by exact_mod_cast Nat.ne_zero_of_lt j.isLt)

@[simp] theorem shiftSite_zero (j : Site L) : shiftSite j 0 = j := by
  apply Fin.ext
  have hh := shiftSite_value j 0
  have hL : (j.val : ℤ) < L := by exact_mod_cast j.isLt
  rw [add_zero, Int.emod_eq_of_lt (by positivity) hL] at hh
  exact_mod_cast hh

theorem shiftSite_shiftSite (j : Site L) (a b : ℤ) :
    shiftSite (shiftSite j a) b = shiftSite j (a + b) := by
  apply Fin.ext
  have hh : ((shiftSite (shiftSite j a) b).val : ℤ) = (shiftSite j (a + b)).val := by
    simp only [shiftSite_value, Int.emod_add_emod, add_assoc]
  exact_mod_cast hh

theorem next_shiftSite (j : Site L) (a : ℤ) : next (shiftSite j a) = shiftSite j (a + 1) := by
  have hn (k : Site L) : next k = shiftSite k 1 := by
    apply Fin.ext
    have hh := shiftSite_value k 1
    have h : ((next k).val : ℤ) = (shiftSite k 1).val := by
      simpa only [next, Int.natCast_mod, Nat.cast_add, Nat.cast_one] using hh.symm
    exact_mod_cast h
  rw [hn, shiftSite_shiftSite]

theorem previous_shiftSite (j : Site L) (a : ℤ) :
    previous (shiftSite j a) = shiftSite j (a - 1) := by
  have hn : next (shiftSite j (a - 1)) = shiftSite j a := by
    rw [next_shiftSite, sub_add_cancel]
  rw [← hn, previous_next_site]

def ringWindow (j : Site L) (r : ℕ) : Finset (Site L) :=
  (Finset.Icc (-(r : ℤ)) (r : ℤ)).image (shiftSite j)

theorem mem_ringWindow {j i : Site L} {r : ℕ} :
    i ∈ ringWindow j r ↔ ∃ k : ℤ, -(r : ℤ) ≤ k ∧ k ≤ r ∧ shiftSite j k = i := by
  simp only [ringWindow, Finset.mem_image, Finset.mem_Icc, and_assoc]

theorem ringWindow_mono (j : Site L) {r s : ℕ} (h : r ≤ s) :
    ringWindow j r ⊆ ringWindow j s := by
  intro i hi
  obtain ⟨k, hklo, hkhi, hi⟩ := mem_ringWindow.mp hi
  have hs : (r : ℤ) ≤ s := by exact_mod_cast h
  exact mem_ringWindow.mpr ⟨k, by omega, by omega, hi⟩

theorem card_ringWindow_le (j : Site L) (r : ℕ) : (ringWindow j r).card ≤ 2 * r + 1 := by
  unfold ringWindow
  refine Finset.card_image_le.trans ?_
  rw [Int.card_Icc]
  omega

theorem mem_ringWindow_of_distance {j i : Site L} {r : ℕ} (h : ringDistance j i ≤ r) :
    i ∈ ringWindow j r := by
  have hi : (i.val : ℤ) < L := by exact_mod_cast i.isLt
  have hj : (j.val : ℤ) < L := by exact_mod_cast j.isLt
  have himod : (i.val : ℤ) % (L : ℤ) = i.val :=
    Int.emod_eq_of_lt (by positivity) hi
  have hpos : shiftSite j ((i.val : ℤ) - j.val) = i := by
    apply Fin.ext
    have he := shiftSite_value j ((i.val : ℤ) - j.val)
    rw [show (j.val : ℤ) + (i.val - j.val) = i.val by omega, himod] at he
    exact_mod_cast he
  by_cases hd : Nat.dist j.val i.val ≤ r
  · exact mem_ringWindow.mpr ⟨(i.val : ℤ) - j.val, by unfold Nat.dist at hd; omega,
      by unfold Nat.dist at hd; omega, hpos⟩
  · have hs : L - Nat.dist j.val i.val ≤ r := by
      unfold ringDistance at h
      omega
    by_cases hji : j.val ≤ i.val
    · rw [Nat.dist_eq_sub_of_le hji] at hs
      let k : ℤ := (i.val : ℤ) - j.val - L
      refine mem_ringWindow.mpr ⟨k, by dsimp [k]; omega, by dsimp [k]; omega, ?_⟩
      apply Fin.ext
      have he := shiftSite_value j k
      rw [show (j.val : ℤ) + k = (i.val : ℤ) - L by dsimp [k]; ring,
        Int.sub_emod, Int.emod_self, sub_zero, Int.emod_emod, himod] at he
      exact_mod_cast he
    · rw [Nat.dist_eq_sub_of_le_right (by omega : i.val ≤ j.val)] at hs
      let k : ℤ := (i.val : ℤ) - j.val + L
      refine mem_ringWindow.mpr ⟨k, by dsimp [k]; omega, by dsimp [k]; omega, ?_⟩
      apply Fin.ext
      have he := shiftSite_value j k
      rw [show (j.val : ℤ) + k = (i.val : ℤ) + L by dsimp [k]; ring,
        Int.add_emod_right, himod] at he
      exact_mod_cast he

theorem ringWindow_eq_univ (j : Site L) {r : ℕ} (hLr : L ≤ r) :
    ringWindow j r = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro i
  apply mem_ringWindow_of_distance
  have hi := i.isLt
  have hj := j.isLt
  unfold ringDistance Nat.dist
  omega

theorem flipSupport_subset_ringWindow_succ {j i : Site L} {r : ℕ}
    (hi : i ∈ ringWindow j r) : flipSupport i ⊆ ringWindow j (r + 1) := by
  obtain ⟨k, hlo, hhi, rfl⟩ := mem_ringWindow.mp hi
  intro a ha
  simp only [flipSupport, Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl
  · exact mem_ringWindow.mpr ⟨k - 1, by omega, by omega, (previous_shiftSite j k).symm⟩
  · exact mem_ringWindow.mpr ⟨k, by omega, by omega, rfl⟩
  · exact mem_ringWindow.mpr ⟨k + 1, by omega, by omega, (next_shiftSite j k).symm⟩

theorem flipSupport_disjoint_ringWindow {j i : Site L} {r : ℕ}
    (hi : i ∉ ringWindow j (r + 1)) : Disjoint (flipSupport i) (ringWindow j r) := by
  refine Finset.disjoint_left.mpr fun a ha hw => hi ?_
  have hs := flipSupport_subset_ringWindow_succ hw
  apply hs
  simp only [flipSupport, Finset.mem_insert, Finset.mem_singleton] at ha ⊢
  rcases ha with rfl | rfl | rfl
  · exact Or.inr (Or.inr (next_previous_site i).symm)
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl (previous_next_site i).symm

def windowInterior (j : Site L) : ℕ → Finset (Site L)
  | 0 => ∅
  | r + 1 => ringWindow j r

def windowBoundary (j : Site L) (r : ℕ) : Finset (Site L) :=
  ringWindow j (r + 1) \ windowInterior j r

theorem windowInterior_subset (j : Site L) (r : ℕ) :
    windowInterior j r ⊆ ringWindow j (r + 1) := by
  cases r with
  | zero => exact Finset.empty_subset _
  | succ n => exact ringWindow_mono j (by omega : n ≤ n + 1 + 1)

theorem flipSupport_subset_of_mem_interior {j i : Site L} {r : ℕ}
    (hi : i ∈ windowInterior j r) : flipSupport i ⊆ ringWindow j r := by
  cases r with
  | zero => simp [windowInterior] at hi
  | succ n => exact flipSupport_subset_ringWindow_succ hi

theorem card_windowInterior_le (j : Site L) (r : ℕ) :
    (windowInterior j r).card ≤ 2 * r + 1 := by
  cases r with
  | zero => simp [windowInterior]
  | succ n => exact (card_ringWindow_le j n).trans (by omega)

private theorem card_ringWindow_shell_le (j : Site L) (r : ℕ) :
    (ringWindow j (r + 1) \ ringWindow j r).card ≤ 2 := by
  let edges : Finset (Site L) := {shiftSite j (-((r + 1 : ℕ) : ℤ)), shiftSite j (r + 1 : ℤ)}
  have hsub : ringWindow j (r + 1) \ ringWindow j r ⊆ edges := by
    intro i hi
    obtain ⟨hlarge, hsmall⟩ := Finset.mem_sdiff.mp hi
    obtain ⟨k, hklo, hkhi, rfl⟩ := mem_ringWindow.mp hlarge
    have hk : k = -((r + 1 : ℕ) : ℤ) ∨ k = (r + 1 : ℤ) := by
      by_contra h
      exact hsmall (mem_ringWindow.mpr ⟨k, by omega, by omega, rfl⟩)
    rcases hk with rfl | rfl <;> simp [edges]
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

theorem card_windowBoundary_le (j : Site L) (r : ℕ) : (windowBoundary j r).card ≤ 4 := by
  cases r with
  | zero =>
    simpa [windowBoundary, windowInterior] using (card_ringWindow_le j 1).trans (by decide : 3 ≤ 4)
  | succ n =>
    let outer := ringWindow j (n + 2) \ ringWindow j (n + 1)
    let inner := ringWindow j (n + 1) \ ringWindow j n
    have hsub : windowBoundary j (n + 1) ⊆ outer ∪ inner := by
      intro i hi
      obtain ⟨hlarge, hsmall⟩ := Finset.mem_sdiff.mp hi
      by_cases hmid : i ∈ ringWindow j (n + 1)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hmid, hsmall⟩)
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hlarge, hmid⟩)
    calc
      _ ≤ (outer ∪ inner).card := Finset.card_le_card hsub
      _ ≤ outer.card + inner.card := Finset.card_union_le _ _
      _ ≤ 2 + 2 := Nat.add_le_add (card_ringWindow_shell_le j (n + 1)) (card_ringWindow_shell_le j n)

end PXP


open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section
namespace PXP

variable {L : ℕ}

private theorem conjugation_mem_ringWindow {j : Site L} {n : ℕ}
    {X A : Matrix (Configuration L) (Configuration L) ℂ}
    (hx : X ∈ PXPRegion.regionAlgebra (ringWindow j n))
    (ha : A ∈ PXPRegion.regionAlgebra (ringWindow j n)) (t : ℝ) :
    matrixConjugation X t A ∈ PXPRegion.regionAlgebra (ringWindow j n) :=
  matrixConjugation_exp_mem (I := Configuration L)
    (S := PXPRegion.regionAlgebra (ringWindow j n)) X A hx ha t

set_option maxHeartbeats 1500000 in
theorem fullPXP_local_conjugation_bound (hL : 2 ≤ L) (σ : ℝ) (hσ : ‖σ‖ ≤ 1)
    (j : Site L) (r : ℕ) (T : ℝ) (A : Matrix (Configuration L) (Configuration L) ℂ)
    (hA : A ∈ PXPRegion.regionAlgebra (ringWindow j r)) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
    ‖matrixConjugation (σ • fullPXP L) t A‖ ≤
      Real.exp ((4 * (r : ℝ) + 2 + 8 * Real.exp (8 * T)) * t) * ‖A‖ := by
  let F (i : Site L) := σ • fullFlipTerm i
  let H := σ • fullPXP L
  let N := max L r
  let Y (n : ℕ) := ∑ i ∈ windowInterior j n, F i
  let supported (n : ℕ) (B : Matrix (Configuration L) (Configuration L) ℂ) : Prop :=
    B ∈ PXPRegion.regionAlgebra (ringWindow j n)
  have hN : L ≤ N := le_max_left _ _
  have hH : H = ∑ i : Site L, F i := by simp [H, F, fullPXP, Finset.smul_sum]
  have hFnorm (i : Site L) : ‖F i‖ ≤ 1 := by
    change ‖σ • fullFlipTerm i‖ ≤ 1
    rw [norm_smul]
    simpa using mul_le_mul hσ (fullFlipTerm_norm_le hL i) (norm_nonneg _) zero_le_one
  have hFregion (i : Site L) {S : Finset (Site L)} (hi : flipSupport i ⊆ S) :
      F i ∈ PXPRegion.regionAlgebra S :=
    (PXPRegion.regionAlgebra S).smul_mem
      (PXPRegion.regionAlgebra_mono hi (fullFlipTerm_in_region i)) (σ : ℂ)
  have hsum (S : Finset (Site L)) : ‖∑ i ∈ S, F i‖ ≤ S.card := calc
    _ ≤ ∑ i ∈ S, ‖F i‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ S, (1 : ℝ) := Finset.sum_le_sum fun i _ => hFnorm i
    _ = _ := by simp
  have hglobal : ‖H‖ ≤ 2 * (N : ℝ) + 1 := by
    rw [hH]
    have h := hsum (Finset.univ : Finset (Site L))
    simp only [Finset.card_univ, Fintype.card_fin] at h
    have h' : (L : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hlocal (n : ℕ) (_ : n ≤ N) : ‖Y n‖ ≤ 2 * (n : ℝ) + 1 := by
    have hcard := card_windowInterior_le j n
    have hcard' : ((windowInterior j n).card : ℝ) ≤ 2 * (n : ℝ) + 1 := by exact_mod_cast hcard
    exact (hsum _).trans hcard'
  have hboundary (n : ℕ) (_ : n < N) (Z : Matrix (Configuration L) (Configuration L) ℂ)
      (hZ : supported n Z) (u : ℝ) (_ : u ∈ Icc (0 : ℝ) T) :
      let B := matrixConjugation (Y n) u Z
      let D := operatorCommutator (Y n - H) B
      supported (min N (n + 2)) D ∧ ‖D‖ ≤ 8 * ‖B‖ := by
    let B := matrixConjugation (Y n) u Z
    let S := ringWindow j (n + 1)
    let W := windowBoundary j n
    let outside := Finset.univ \ S
    have hY : supported n (Y n) := by
      apply (PXPRegion.regionAlgebra (ringWindow j n)).sum_mem
      intro i hi
      exact hFregion i (flipSupport_subset_of_mem_interior hi)
    have hB : B ∈ PXPRegion.regionAlgebra (ringWindow j n) :=
      conjugation_mem_ringWindow (j := j) (n := n) hY hZ u
    have hsplit : H = (∑ i ∈ outside, F i) + (∑ i ∈ W, F i) + Y n := by
      rw [hH, add_assoc]
      have hs₁ := Finset.sum_sdiff (f := F) (windowInterior_subset j n)
      have hs₂ := Finset.sum_sdiff (f := F) (Finset.subset_univ S)
      rw [show (∑ i ∈ W, F i) + Y n = ∑ i ∈ S, F i from hs₁, ← hs₂]
    have hdiff : Y n - H = (∑ i ∈ outside, -F i) + ∑ i ∈ W, -F i := by
      rw [hsplit, Finset.sum_neg_distrib, Finset.sum_neg_distrib]
      abel
    have hOutside : ∑ i ∈ outside, operatorCommutator (-F i) B = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hi' : i ∉ S := (Finset.mem_sdiff.mp hi).2
      have hcomm := PXPRegion.regionAlgebra_commute_of_disjoint
        (flipSupport_disjoint_ringWindow hi') (hFregion i (by rfl)) hB
      exact sub_eq_zero.mpr hcomm.neg_left.eq
    have heq : operatorCommutator (Y n - H) B =
        ∑ i ∈ W, operatorCommutator (-F i) B := by
      rw [hdiff, operatorCommutator_add_left, operatorCommutator_sum_left,
        operatorCommutator_sum_left, hOutside, zero_add]
    change supported (min N (n + 2)) (operatorCommutator (Y n - H) B) ∧
      ‖operatorCommutator (Y n - H) B‖ ≤ 8 * ‖B‖
    rw [heq]
    constructor
    · by_cases hm : n + 2 ≤ N
      · rw [min_eq_right hm]
        let alg := PXPRegion.regionAlgebra (ringWindow j (n + 2)) (σ := Bool)
        have hBB : B ∈ alg := PXPRegion.regionAlgebra_mono (ringWindow_mono j (by omega)) hB
        apply alg.sum_mem
        intro i hi
        have hiS := (Finset.mem_sdiff.mp hi).1
        have hFi : F i ∈ alg := hFregion i (flipSupport_subset_ringWindow_succ hiS)
        exact alg.sub_mem (alg.mul_mem (alg.neg_mem hFi) hBB) (alg.mul_mem hBB (alg.neg_mem hFi))
      · rw [min_eq_left (by omega : N ≤ n + 2)]
        change _ ∈ PXPRegion.regionAlgebra (ringWindow j N)
        rw [ringWindow_eq_univ j hN]
        exact PXPRegion.regionAlgebra_univ _
    · have hc : (W.card : ℝ) ≤ 4 := by exact_mod_cast card_windowBoundary_le j n
      calc
        _ ≤ ∑ i ∈ W, ‖operatorCommutator (-F i) B‖ := norm_sum_le _ _
        _ ≤ ∑ _i ∈ W, 2 * ‖B‖ := by
          apply Finset.sum_le_sum
          intro i _
          have hi : ‖-F i‖ ≤ 1 := by simpa only [norm_neg] using hFnorm i
          calc
            _ ≤ (2 * ‖-F i‖) * ‖B‖ := operatorCommutator_norm_le (-F i) B
            _ ≤ 2 * ‖B‖ := by nlinarith [mul_le_mul_of_nonneg_right hi (norm_nonneg B)]
        _ = (W.card : ℝ) * (2 * ‖B‖) := by simp [nsmul_eq_mul]
        _ ≤ 4 * (2 * ‖B‖) := mul_le_mul_of_nonneg_right hc (by positivity)
        _ = _ := by ring
  exact local_conjugation_bound H Y supported N T 8 (by norm_num) hglobal hlocal hboundary
    r (le_max_right _ _) A hA t ht

theorem deformation_conjugation_bound (hL : 2 ≤ L) (σ : ℝ) (hσ : ‖σ‖ ≤ 1)
    (r : ℕ) (terms : Interaction L) (ha : IsAdmissible r terms) {t T : ℝ}
    (ht : t ∈ Icc (0 : ℝ) T) :
    ‖matrixConjugation (σ • fullPXP L) t (deformation terms)‖ ≤
      Real.exp ((4 * (r : ℝ) + 2 + 8 * Real.exp (8 * T)) * t) * ((L : ℝ) * interactionNorm terms) := by
  let H := σ • fullPXP L
  let K := Real.exp ((4 * (r : ℝ) + 2 + 8 * Real.exp (8 * T)) * t)
  have hl (S : Finset (Site L)) : ‖matrixConjugation H t (onChain (terms S))‖ ≤ K * ‖terms S‖ := by
    by_cases hs : S.Nonempty ∧ HasDiameterAtMost S r
    · obtain ⟨⟨i, hi⟩, hd⟩ := hs
      have hsub : S ⊆ ringWindow i r :=
        fun j hj => mem_ringWindow_of_distance (hd i hi j hj)
      have hregion := PXPRegion.regionAlgebra_mono hsub (onChain_in_region S (terms S))
      exact (fullPXP_local_conjugation_bound hL σ hσ i r T _ hregion t ht).trans
        (mul_le_mul_of_nonneg_left (norm_onChain_le _) (Real.exp_nonneg _))
    · have hz : terms S = 0 := ha.2.1 S (by
        simpa only [not_and_or, Finset.not_nonempty_iff_eq_empty] using hs)
      have hz' : onChain (0 : Matrix (LocalConfiguration S) (LocalConfiguration S) ℂ) = 0 := by
        ext x y
        simp [onChain]
      rw [hz, hz']
      simp [matrixConjugation]
  have he : matrixConjugation H t (deformation terms) =
      ∑ S, matrixConjugation H t (onChain (terms S)) := by
    simp only [matrixConjugation, deformation, Finset.mul_sum, Finset.sum_mul]
  calc
    _ ≤ ∑ S, ‖matrixConjugation H t (onChain (terms S))‖ := by
      change ‖matrixConjugation H t (deformation terms)‖ ≤ _
      rw [he]
      exact norm_sum_le _ _
    _ ≤ ∑ S, K * ‖terms S‖ := Finset.sum_le_sum fun S _ => hl S
    _ = K * ∑ S, ‖terms S‖ := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_local_norms_le terms (ha.2.1 ∅ (Or.inl rfl)))
      (Real.exp_nonneg _)

end PXP


open Matrix
open scoped Classical Matrix.Norms.L2Operator

noncomputable section
namespace PXP

variable {L : ℕ}

abbrev FullMatrix (L : ℕ) := Matrix (Configuration L) (Configuration L) ℂ

def restrictBlockade (A : FullMatrix L) : BlockadedMatrix L :=
  A.submatrix Subtype.val Subtype.val

theorem preservesBlockade_add {A B : FullMatrix L} (hA : PreservesBlockade A)
    (hB : PreservesBlockade B) : PreservesBlockade (A + B) := by
  intro x y hx
  rw [Matrix.add_apply, hA x y hx, hB x y hx, add_zero]

theorem preservesBlockade_mul {A B : FullMatrix L} (hA : PreservesBlockade A)
    (hB : PreservesBlockade B) : PreservesBlockade (A * B) := by
  intro x y hx
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro z _
  by_cases hz : Blockaded z
  · simpa only [zero_mul] using congrArg (· * B z y.val) (hA x ⟨z, hz⟩ hx)
  · rw [hB z y hz, mul_zero]

theorem preservesBlockade_smul {A : FullMatrix L} (hA : PreservesBlockade A)
    (c : ℂ) : PreservesBlockade (c • A) := by
  intro x y hx
  rw [Matrix.smul_apply, hA x y hx, smul_zero]

private theorem preservesBlockade_one : PreservesBlockade (1 : FullMatrix L) := by
  intro x y hx
  exact Matrix.one_apply_ne (fun h => hx (h.symm ▸ y.property))

theorem preservesBlockade_pow {A : FullMatrix L} (hA : PreservesBlockade A) (n : ℕ) :
    PreservesBlockade (A ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using preservesBlockade_one
  | succ n ih => rw [pow_succ]; exact preservesBlockade_mul ih hA

theorem restrictBlockade_mul (A : FullMatrix L) {B : FullMatrix L} (hB : PreservesBlockade B) :
    restrictBlockade (A * B) = restrictBlockade A * restrictBlockade B := by
  ext x y
  simp only [restrictBlockade, Matrix.submatrix_apply, Matrix.mul_apply]
  let f (z : Configuration L) := A x.val z * B z y.val
  change ∑ z : Configuration L, f z = ∑ z : BlockadedConfiguration L, f z.val
  have hsub := Finset.sum_subtype_eq_sum_filter (s := (Finset.univ : Finset (Configuration L)))
    (p := Blockaded) f
  simp only [Finset.subtype_univ] at hsub
  rw [hsub, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro z _
  by_cases hz : Blockaded z
  · rw [ite_eq_left hz]
  · simp [hz, f, hB z y hz]

@[simp] theorem restrictBlockade_smul (A : FullMatrix L) (c : ℂ) :
    restrictBlockade (c • A) = c • restrictBlockade A := rfl

@[simp] theorem restrictBlockade_one : restrictBlockade (1 : FullMatrix L) = 1 := by
  ext x y
  simp [restrictBlockade, Matrix.one_apply, Subtype.val_inj]

theorem restrictBlockade_pow {A : FullMatrix L} (hA : PreservesBlockade A) (n : ℕ) :
    restrictBlockade (A ^ n) = (restrictBlockade A) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => simp only [pow_succ, restrictBlockade_mul _ hA, ih]

theorem preservesBlockade_exp {A : FullMatrix L} (hA : PreservesBlockade A) :
    PreservesBlockade (NormedSpace.exp A) := by
  intro x y hx
  let e : FullMatrix L →+ ℂ := ⟨⟨fun B => B x y.val, rfl⟩, fun _ _ => rfl⟩
  have hs := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) A).map e
    (continuous_id.matrix_elem x y.val)
  change HasSum (fun n : ℕ => e ((↑n.factorial : ℂ)⁻¹ • A ^ n))
    (e (NormedSpace.exp A)) at hs
  have hz : (fun n : ℕ => e ((↑n.factorial : ℂ)⁻¹ • A ^ n)) = fun _ => 0 := by
    funext n
    change ((↑n.factorial : ℂ)⁻¹ • A ^ n) x y.val = 0
    exact preservesBlockade_smul (preservesBlockade_pow hA n) _ x y hx
  rw [hz] at hs
  exact hs.unique hasSum_zero

theorem restrictBlockade_exp {A : FullMatrix L} (hA : PreservesBlockade A) :
    restrictBlockade (NormedSpace.exp A) = NormedSpace.exp (restrictBlockade A) := by
  ext x y
  let ef : FullMatrix L →+ ℂ := ⟨⟨fun B => B x.val y.val, rfl⟩, fun _ _ => rfl⟩
  let eb : BlockadedMatrix L →+ ℂ := ⟨⟨fun B => B x y, rfl⟩, fun _ _ => rfl⟩
  have hf := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) A).map ef
    (continuous_id.matrix_elem x.val y.val)
  have hb := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (restrictBlockade A)).map eb
    (continuous_id.matrix_elem x y)
  change HasSum (fun n : ℕ => ef ((↑n.factorial : ℂ)⁻¹ • A ^ n))
    (ef (NormedSpace.exp A)) at hf
  have he : (fun n : ℕ => ef ((↑n.factorial : ℂ)⁻¹ • A ^ n)) =
      fun n : ℕ => eb ((↑n.factorial : ℂ)⁻¹ • restrictBlockade A ^ n) := by
    funext n
    change (restrictBlockade ((↑n.factorial : ℂ)⁻¹ • A ^ n)) x y =
      ((↑n.factorial : ℂ)⁻¹ • restrictBlockade A ^ n) x y
    rw [restrictBlockade_smul, restrictBlockade_pow hA]
  rw [he] at hf
  exact hf.unique hb

theorem restrictBlockade_norm_le (A : FullMatrix L) : ‖restrictBlockade A‖ ≤ ‖A‖ := by
  let e : BlockadedConfiguration L ↪ Configuration L := ⟨Subtype.val, Subtype.val_injective⟩
  exact norm_compress_le e A

theorem restrictBlockade_conjugation {A B : FullMatrix L} (hA : PreservesBlockade A)
    (hB : PreservesBlockade B) (t : ℝ) :
    restrictBlockade (matrixConjugation A t B) =
      matrixConjugation (restrictBlockade A) t (restrictBlockade B) := by
  have h (u : ℝ) : PreservesBlockade (u • A) := preservesBlockade_smul hA (u : ℂ)
  unfold matrixConjugation matrixFlow
  rw [restrictBlockade_mul _ (preservesBlockade_exp (h (-t))), restrictBlockade_mul _ hB,
    restrictBlockade_exp (h t), restrictBlockade_exp (h (-t))]
  rfl

theorem hPXP_local_perturbation_bound (hL : 2 ≤ L) (σ : ℝ) (hσ : ‖σ‖ ≤ 1)
    (r : ℕ) (terms : Interaction L) (ha : IsAdmissible r terms) {t T : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) T) :
    ‖matrixConjugation (σ • hPXP L) t (restrictBlockade (deformation terms))‖ ≤
      Real.exp ((4 * (r : ℝ) + 2 + 8 * Real.exp (8 * T)) * t) * ((L : ℝ) * interactionNorm terms) := by
  have hp : PreservesBlockade (σ • fullPXP L) :=
    preservesBlockade_smul (fullPXP_preservesBlockade hL) (σ : ℂ)
  have hr : restrictBlockade (σ • fullPXP L) = σ • hPXP L :=
    congrArg (σ • ·) (fullPXP_restricts hL)
  rw [← hr, ← restrictBlockade_conjugation hp ha.2.2 t]
  exact (restrictBlockade_norm_le _).trans (deformation_conjugation_bound hL σ hσ r terms ha ht)

def localImaginaryFactor (r : ℕ) (s : ℝ) : ℝ :=
  Real.exp ((4 * (r : ℝ) + 2 + 8 * Real.exp (8 * s)) * s)

theorem parent_neel_imaginary_comparison (hL : 2 ≤ L) (r : ℕ) (terms : Interaction L)
    (ha : IsAdmissible r terms) (σ : ℝ) (hσ : ‖σ‖ ≤ 1) (s : ℝ) (hs : 0 ≤ s) :
    ‖WithLp.toLp 2 ((matrixFlow (σ • hPXP L) s).mulVec (neel L 0))‖ ≤
      Real.exp (s * (L : ℝ) * (localImaginaryFactor r s * interactionNorm terms)) *
        ‖WithLp.toLp 2 ((matrixFlow (σ • parent terms) s).mulVec (neel L 0))‖ := by
  let X := σ • hPXP L
  let V := restrictBlockade (deformation terms)
  let K := localImaginaryFactor r s * ((L : ℝ) * interactionNorm terms)
  have hsum : 0 ≤ (L : ℝ) * interactionNorm terms :=
    (Finset.sum_nonneg fun B _ => norm_nonneg (terms B)).trans
      (sum_local_norms_le terms (ha.2.1 ∅ (Or.inl rfl)))
  have hK (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) s) :
      ‖matrixConjugation X u (σ • V)‖ ≤ K := by
    have he : matrixConjugation X u (σ • V) = σ • matrixConjugation X u V := by
      simp only [matrixConjugation, Matrix.mul_smul, Matrix.smul_mul]
    rw [he, norm_smul, mul_comm]
    refine (mul_le_of_le_one_right (norm_nonneg _) hσ).trans ?_
    refine (hPXP_local_perturbation_bound hL σ hσ r terms ha hu).trans ?_
    apply mul_le_mul_of_nonneg_right _ hsum
    rw [localImaginaryFactor, Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_left hu.2 (by positivity)
  let v : EuclideanSpace ℂ (BlockadedConfiguration L) := WithLp.toLp 2 (neel L 0)
  have h := imaginary_vector_norm_comparison X (σ • V) v s K hs hK
  have hX : X + σ • V = σ • parent terms := by
    simp only [parent, smul_add, X, V, restrictBlockade]
  have he : K * s = s * (L : ℝ) * (localImaginaryFactor r s * interactionNorm terms) := by
    dsimp [K]
    ring
  rw [hX, he] at h
  exact h

end PXP


open Matrix
open scoped Classical Matrix.Norms.L2Operator

noncomputable section
namespace PXP

variable {L : ℕ}

def evenNeel (hL : Even L) : BlockadedConfiguration L :=
  ⟨evenSpinEmbed L (fun _ => true), by
    intro j hj
    by_cases he : j.val % 2 = 0
    · have hn := (even_neighbors_odd hL ⟨j, he⟩).1
      rw [evenSpinEmbed_at_odd _ _ hn] at hj
      exact Bool.false_ne_true hj.2
    · rw [evenSpinEmbed_at_odd _ _ he] at hj
      exact Bool.false_ne_true hj.1⟩

theorem neel_eq_basis (hL : Even L) :
    neel L 0 = Pi.single (evenNeel hL) (1 : ℂ) := by
  funext x
  have hsite (j : Site L) :
      (evenNeel hL).val j = decide (j.val % 2 = ((0 : Fin 2).val)) := by
    change (if _h : j.val % 2 = 0 then true else false) = decide (j.val % 2 = 0)
    by_cases he : j.val % 2 = 0 <;> simp [he]
  have he : (∀ j : Site L, x.val j = decide (j.val % 2 = ((0 : Fin 2).val))) ↔
      x = evenNeel hL := by
    simp_rw [← hsite]
    exact ⟨fun h => Subtype.ext (funext h), fun h => by rw [h]; exact fun _ => rfl⟩
  rw [neel, if_congr he rfl rfl, Pi.single_apply]

private def paritySign (x : Configuration L) : ℂ :=
  ∏ j : Site L, if x j then -1 else 1

private theorem paritySign_sq (x : Configuration L) : paritySign x * paritySign x = 1 := by
  rw [paritySign, ← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro j _
  cases x j <;> norm_num

private theorem paritySign_flip (x : Configuration L) (j : Site L) :
    paritySign (flipAt x j) = -paritySign x := by
  unfold paritySign
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  have h : (∏ i ∈ (Finset.univ : Finset (Site L)).erase j, (if flipAt x j i then (-1 : ℂ) else 1)) =
      ∏ i ∈ (Finset.univ : Finset (Site L)).erase j, (if x i then (-1 : ℂ) else 1) := by
    apply Finset.prod_congr rfl
    intro i hi
    rw [flipAt_other _ (Finset.mem_erase.mp hi).1]
  rw [h, flipAt_same]
  cases x j <;> simp

private theorem parity_conjugates_flipTerm (j : Site L) :
    Matrix.diagonal (paritySign (L := L)) * fullFlipTerm j * Matrix.diagonal paritySign =
      -fullFlipTerm j := by
  ext x y
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.neg_apply]
  unfold fullFlipTerm
  split
  · rename_i h
    rw [h.2, paritySign_flip, mul_one, neg_mul, paritySign_sq]
  · simp

private theorem parity_conjugates_fullPXP (L : ℕ) :
    Matrix.diagonal (paritySign (L := L)) * fullPXP L * Matrix.diagonal paritySign = -fullPXP L := by
  unfold fullPXP
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => parity_conjugates_flipTerm j

theorem fullPXP_exp_diagonal_sign (s : ℝ) (x : Configuration L) :
    (NormedSpace.exp ((-s) • fullPXP L)) x x = (NormedSpace.exp (s • fullPXP L)) x x := by
  let P : FullMatrix L := Matrix.diagonal paritySign
  have hP : P * P = 1 := by
    dsimp only [P]
    rw [Matrix.diagonal_mul_diagonal]
    ext a b
    simp [Matrix.diagonal_apply, Matrix.one_apply, paritySign_sq]
  let U : (FullMatrix L)ˣ := ⟨P, P, hP, hP⟩
  have hc : P * (s • fullPXP L) * P = (-s) • fullPXP L := by
    rw [Matrix.mul_smul, Matrix.smul_mul, parity_conjugates_fullPXP, smul_neg, neg_smul]
  have h := Matrix.exp_units_conj U (s • fullPXP L)
  change NormedSpace.exp (P * (s • fullPXP L) * P) =
    P * NormedSpace.exp (s • fullPXP L) * P at h
  rw [hc] at h
  rw [h]
  dsimp only [P]
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_right_comm, paritySign_sq, one_mul]

private theorem exp_fullPXP_cast (L : ℕ) (s : ℝ) :
    (NormedSpace.exp (s • fullPXPReal L)).map Complex.ofReal =
      NormedSpace.exp (s • fullPXP L) := by
  let f : Matrix (Configuration L) (Configuration L) ℝ →+* FullMatrix L :=
    Complex.ofRealHom.mapMatrix
  have hf : Continuous f :=
    continuous_matrix fun x y => Complex.continuous_ofReal.comp (continuous_id.matrix_elem x y)
  have hsmul (u : ℝ) (B : Matrix (Configuration L) (Configuration L) ℝ) :
      f (u • B) = u • f B := by
    ext x y
    exact Complex.ofReal_mul _ _
  have hcast : f (fullPXPReal L) = fullPXP L := fullPXPReal_cast L
  have hreal := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (s • fullPXPReal L)).map
    f.toAddMonoidHom hf
  change HasSum (fun n : ℕ => f ((↑n.factorial : ℝ)⁻¹ • (s • fullPXPReal L) ^ n))
    (f (NormedSpace.exp (s • fullPXPReal L))) at hreal
  simp only [hsmul, map_pow, hcast] at hreal
  exact hreal.unique (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (s • fullPXP L))

theorem hPXP_pressure_diagonal {L : ℕ} (hL : 2 ≤ L) (he : Even L) (s : ℝ) (hs : 0 ≤ s) :
    let q := evenNeel he
    let bound := Real.exp (2 * s * ((L / 2 : ℕ) : ℝ)) / (2 : ℝ) ^ (L / 2)
    bound ≤ ((matrixFlow (hPXP L) (2 * s)) q q).re ∧
    bound ≤ ((matrixFlow (hPXP L) (-(2 * s))) q q).re := by
  let q := evenNeel he
  have hp := fullPXPReal_pressure he s hs
  have hrestrict (u : ℝ) :
      matrixFlow (hPXP L) u q q = (matrixFlow (fullPXP L) u) q.val q.val := by
    have hu : PreservesBlockade (u • fullPXP L) :=
      preservesBlockade_smul (fullPXP_preservesBlockade hL) (u : ℂ)
    have hr : restrictBlockade (u • fullPXP L) = u • hPXP L :=
      congrArg (u • ·) (fullPXP_restricts hL)
    have h := (restrictBlockade_exp hu).trans (congrArg NormedSpace.exp hr)
    exact (congrArg (fun B : BlockadedMatrix L => B q q) h).symm
  have hdiag : ((NormedSpace.exp ((2 * s) • fullPXP L)) q.val q.val).re =
      (NormedSpace.exp ((2 * s) • fullPXPReal L)) q.val q.val := by
    rw [← exp_fullPXP_cast L (2 * s), Matrix.map_apply, Complex.ofReal_re]
  refine ⟨?_, ?_⟩
  · rw [hrestrict, matrixFlow, hdiag]
    exact hp
  · rw [hrestrict, matrixFlow, fullPXP_exp_diagonal_sign, hdiag]
    exact hp

private theorem norm_exp_mul_basis_sq {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (hA : A.IsHermitian) (j : I) (s : ℝ) :
    ‖WithLp.toLp 2 ((matrixFlow A s).mulVec (Pi.single j 1))‖ ^ 2 =
      ((matrixFlow A (2 * s)) j j).re := by
  let E := matrixFlow A s
  have hE : Eᴴ = E := by
    dsimp [E, matrixFlow]
    rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, star_trivial, hA.eq]
  have hh : matrixFlow A (2 * s) = Eᴴ * E := by
    rw [hE]
    simp only [matrixFlow, two_mul, add_smul]
    exact Matrix.exp_add_of_commute _ _ (Commute.refl _)
  rw [Matrix.mulVec_single_one, EuclideanSpace.norm_sq_eq, hh, Matrix.mul_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  change ‖E i j‖ ^ 2 = ((starRingEnd ℂ) (E i j) * E i j).re
  rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

theorem hPXP_neel_norm_pressure (hL : 2 ≤ L) (he : Even L) (s : ℝ) (hs : 0 ≤ s) :
    let bound := Real.exp (2 * s * ((L / 2 : ℕ) : ℝ)) / (2 : ℝ) ^ (L / 2)
    bound ≤ ‖WithLp.toLp 2 ((matrixFlow (hPXP L) s).mulVec (neel L 0))‖ ^ 2 ∧
    bound ≤ ‖WithLp.toLp 2 ((matrixFlow (hPXP L) (-s)).mulVec (neel L 0))‖ ^ 2 := by
  rw [neel_eq_basis he, norm_exp_mul_basis_sq _ (hPXP_isHermitian hL),
    norm_exp_mul_basis_sq _ (hPXP_isHermitian hL), mul_neg]
  exact hPXP_pressure_diagonal hL he s hs

end PXP


open Matrix
open scoped Classical InnerProductSpace Matrix.Norms.L2Operator

noncomputable section
namespace PXP

variable {L : ℕ}

theorem deformation_isHermitian (r : ℕ) (terms : Interaction L) (ha : IsAdmissible r terms) :
    (deformation terms).IsHermitian := by
  have hf (S : Finset (Site L)) : star (onChain (terms S)) = onChain (terms S) := by
    rw [← regionExtend_eq_onChain, ← map_star]
    exact congrArg (PXPRegion.regionExtend S) (ha.1 S).eq
  change star (∑ S, onChain (terms S)) = ∑ S, onChain (terms S)
  rw [star_sum]
  exact Finset.sum_congr rfl fun S _ => hf S

theorem parent_isHermitian (hL : 2 ≤ L) (r : ℕ) (terms : Interaction L)
    (ha : IsAdmissible r terms) : (parent terms).IsHermitian :=
  (hPXP_isHermitian hL).add ((deformation_isHermitian r terms ha).submatrix Subtype.val)

set_option synthInstance.maxHeartbeats 120000 in
private theorem toEuclideanCLM_exp {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ) :
    Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ) (NormedSpace.exp A) =
      NormedSpace.exp (Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ) A) := by
  let f := Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ)
  have hf : Continuous f := f.toAlgEquiv.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional
  have hs := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) A).map f.toAddMonoidHom hf
  change HasSum (fun n : ℕ => f ((↑n.factorial : ℂ)⁻¹ • A ^ n)) (f (NormedSpace.exp A)) at hs
  simp only [map_smul, map_pow] at hs
  exact hs.unique (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (f A))

private theorem tower_neel_exp_upper (heven : Even L) (H : BlockadedMatrix L) (hH : H.IsHermitian)
    (base gap : ℝ) (hgap : 0 < gap)
    (states : Fin (L + 1) → BlockadedConfiguration L → ℂ)
    (energies : ∀ k,
      H.mulVec (states k) = ((base + (k.val : ℝ) * gap : ℝ) : ℂ) • states k)
    (span_eq : Submodule.span ℂ (Set.range states) = cyclicSubspace H (neel L 0))
    (t upper : ℝ) (hupper : ∀ k : Fin (L + 1), t * (base + (k.val : ℝ) * gap) ≤ upper) :
    ‖WithLp.toLp 2 ((matrixFlow H t).mulVec (neel L 0))‖ ≤ Real.exp upper := by
  let e := (WithLp.linearEquiv 2 ℂ (BlockadedConfiguration L → ℂ)).symm
  let A := Matrix.toEuclideanCLM (n := BlockadedConfiguration L) (𝕜 := ℂ) H
  let v (k : Fin (L + 1)) := e (states k)
  let w := e (neel L 0)
  have hstar : star A = A := by
    change star (Matrix.toEuclideanCLM (n := BlockadedConfiguration L) (𝕜 := ℂ) H) = A
    rw [← map_star]
    exact congrArg (fun M => Matrix.toEuclideanCLM (n := BlockadedConfiguration L) (𝕜 := ℂ) M) hH.eq
  have hSym : A.toLinearMap.IsSymmetric := by
    intro a b
    change ⟪A a, b⟫_ℂ = ⟪a, A b⟫_ℂ
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint, hstar]
  have hEnergy : ∀ k : Fin (L + 1), A (v k) = ((base + (k.val : ℝ) * gap : ℝ) : ℂ) • v k := by
    intro k
    change e (H.mulVec (states k)) = _
    rw [energies k, map_smul]
  have hInj : Function.Injective fun k : Fin (L + 1) => base + (k.val : ℝ) * gap := by
    intro k j h
    apply Fin.ext
    have hm : (k.val : ℝ) * gap = (j.val : ℝ) * gap := by linarith only [h]
    exact_mod_cast mul_right_cancel₀ hgap.ne' hm
  have hm : neel L 0 ∈ Submodule.span ℂ (Set.range states) := by
    rw [span_eq]
    exact neel_mem_cyclicSubspace H
  have hw : w ∈ Submodule.span ℂ (Set.range v) := by
    have hh := Submodule.mem_map_of_mem (f := e.toLinearMap) hm
    rwa [Submodule.map_span, ← Set.range_comp'] at hh
  have hn : ‖w‖ = 1 := by
    rw [show w = WithLp.toLp 2 (neel L 0) from rfl, neel_eq_basis heven]
    change ‖EuclideanSpace.single (evenNeel heven) (1 : ℂ)‖ = 1
    simp
  have hb := PXPRevival.exp_norm_of_real_eigenspan A v (fun k => base + (k.val : ℝ) * gap)
    hSym hInj hEnergy w hw t upper hupper
  have he : Matrix.toEuclideanCLM (n := BlockadedConfiguration L) (𝕜 := ℂ) (matrixFlow H t) =
      NormedSpace.exp ((t : ℂ) • A) := by
    change Matrix.toEuclideanCLM (n := BlockadedConfiguration L) (𝕜 := ℂ)
      (NormedSpace.exp ((t : ℂ) • H)) = _
    rw [toEuclideanCLM_exp, map_smul]
  rw [← he, hn, mul_one] at hb
  exact hb

theorem tower_spacing_lower (hL : 2 ≤ L) (he : Even L) (r : ℕ) (terms : Interaction L)
    (ha : IsAdmissible r terms) (base gap : ℝ) (hgap : 0 < gap)
    (states : Fin (L + 1) → BlockadedConfiguration L → ℂ)
    (energies : ∀ k,
      (parent terms).mulVec (states k) = ((base + (k.val : ℝ) * gap : ℝ) : ℂ) • states k)
    (span_eq : Submodule.span ℂ (Set.range states) = cyclicSubspace (parent terms) (neel L 0))
    (s : ℝ) (hs : 0 < s) :
    1 - Real.log 2 / (2 * s) - 2 * localImaginaryFactor r s * interactionNorm terms ≤ gap := by
  have hParent := parent_isHermitian hL r terms ha
  have hPlus := tower_neel_exp_upper he _ hParent base gap hgap states energies span_eq
    s (s * (base + L * gap)) (by
      intro k
      have hk : (k.val : ℝ) ≤ L := by exact_mod_cast Nat.le_of_lt_succ k.isLt
      gcongr)
  have hMinus := tower_neel_exp_upper he _ hParent base gap hgap states energies span_eq
    (-s) (-s * base) (by
      intro k
      have hk : 0 ≤ (k.val : ℝ) * gap := by positivity
      nlinarith [mul_nonneg hs.le hk])
  have hcPlus := parent_neel_imaginary_comparison hL r terms ha (1 : ℝ) (by simp) s hs.le
  simp only [one_smul] at hcPlus
  have hcMinus := parent_neel_imaginary_comparison hL r terms ha (-1 : ℝ) (by simp) s hs.le
  have hf (H : BlockadedMatrix L) : matrixFlow ((-1 : ℝ) • H) s = matrixFlow H (-s) := by
    simp only [matrixFlow, neg_smul, one_smul, smul_neg]
  simp only [hf] at hcMinus
  have hp := hPXP_neel_norm_pressure hL he s hs.le
  have heL : 2 * ((L / 2 : ℕ) : ℝ) = (L : ℝ) := by
    obtain ⟨l, hl⟩ := he
    exact_mod_cast (show 2 * (L / 2) = L by omega)
  have hform : Real.exp (2 * s * ((L / 2 : ℕ) : ℝ)) / (2 : ℝ) ^ (L / 2) =
      Real.exp ((s - Real.log 2 / 2) * (L : ℝ)) := by
    have hden : (2 : ℝ) ^ (L / 2) = Real.exp (((L / 2 : ℕ) : ℝ) * Real.log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [hden, ← Real.exp_sub]
    congr 1
    rw [show ((L / 2 : ℕ) : ℝ) = (L : ℝ) / 2 by linarith only [heL]]
    ring
  dsimp only at hp
  rw [hform] at hp
  have hpositive : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hb := PXPRevival.spacing_of_finite_pressure (L : ℝ) s base gap
    (localImaginaryFactor r s * interactionNorm terms) hpositive hs
    (hp.1.trans (pow_le_pow_left₀ (norm_nonneg _)
      (hcPlus.trans (mul_le_mul_of_nonneg_left hPlus (Real.exp_nonneg _))) 2))
    (hp.2.trans (pow_le_pow_left₀ (norm_nonneg _)
      (hcMinus.trans (mul_le_mul_of_nonneg_left hMinus (Real.exp_nonneg _))) 2))
  simpa only [← mul_assoc] using hb

def pxpNormFloor (r : ℕ) : ℝ :=
  min (1 / 100000) (1 / (10000 * localImaginaryFactor r 4096))

theorem pxpNormFloor_pos (r : ℕ) : 0 < pxpNormFloor r := by
  unfold pxpNormFloor localImaginaryFactor
  exact lt_min (by norm_num) (by positivity)

theorem small_perturbation_revival_time_window (hL : 2 ≤ L) (he : Even L) (r : ℕ)
    (terms : Interaction L) (ha : IsAdmissible r terms)
    (base gap : ℝ) (hgap : 0 < gap)
    (states : Fin (L + 1) → BlockadedConfiguration L → ℂ)
    (energies : ∀ k, states k ≠ 0 ∧
      (parent terms).mulVec (states k) = ((base + (k.val : ℝ) * gap : ℝ) : ℂ) • states k)
    (span_eq : Submodule.span ℂ (Set.range states) = cyclicSubspace (parent terms) (neel L 0))
    (hsmall : interactionNorm terms ≤ pxpNormFloor r) :
    568 / 128 ≤ 2 * Real.pi / gap ∧ 2 * Real.pi / gap ≤ 805 / 128 := by
  let eps := interactionNorm terms
  let M := localImaginaryFactor r 4096
  have hM : 0 < M := Real.exp_pos _
  have hsmall₁ : eps ≤ 1 / 100000 := hsmall.trans (min_le_left _ _)
  have hsmall₂ : eps * (10000 * M) ≤ 1 :=
    (le_div_iff₀ (mul_pos (by norm_num) hM)).mp (hsmall.trans (min_le_right _ _))
  have herr : 2 * M * eps ≤ 1 / 5000 := by nlinarith only [hsmall₂]
  have hup := tower_spacing_upper hL ha base gap states energies
  have hlo := tower_spacing_lower hL he r terms ha base gap hgap states
    (fun k => (energies k).2) span_eq 4096 (by norm_num)
  change 1 - Real.log 2 / (2 * 4096) - 2 * M * eps ≤ gap at hlo
  change gap ≤ Real.sqrt 2 + 2 * eps at hup
  have hlog2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  have hsqrt : Real.sqrt 2 ≤ 14143 / 10000 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg (2 : ℝ)]
  exact PXPRevival.duration_in_grid_of_spacing
    (by linarith only [hlo, herr, hlog2]) (by linarith only [hup, hsqrt, hsmall₁])

end PXP


open Set Matrix
open scoped Classical Matrix.Norms.L2Operator

noncomputable section
namespace PXP

variable {L : ℕ}

def centersIn (L a b : ℕ) : Finset (Site L) :=
  Finset.univ.filter fun k => a ≤ k.val ∧ k.val ≤ b

@[simp] theorem mem_centersIn {a b : ℕ} {k : Site L} :
    k ∈ centersIn L a b ↔ a ≤ k.val ∧ k.val ≤ b := by simp [centersIn]

def cutSite (hL : 76 ≤ L) (i : ℕ) (hi : i ≤ 72) : Site L :=
  ⟨i, by omega⟩

def realtimeGenerator (A : FullMatrix L) : FullMatrix L := (-Complex.I) • A

theorem realtimeGenerator_skew {A : FullMatrix L} (hA : A.IsHermitian) :
    star (realtimeGenerator A) = -realtimeGenerator A := by
  change star ((-Complex.I) • A) = -((-Complex.I) • A)
  rw [star_smul, show star A = A from hA.eq]
  simp

def cutGenerator (S : Finset (Site L)) : FullMatrix L :=
  ∑ i ∈ S, realtimeGenerator (fullFlipTerm i)

theorem cutGenerator_skew (hL : 2 ≤ L) (S : Finset (Site L)) :
    star (cutGenerator S) = -cutGenerator S := by
  unfold cutGenerator
  rw [star_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => realtimeGenerator_skew (fullFlipTerm_isHermitian hL i)

theorem cut_interior_flip_terms_commute_of_separation {i j : Site L}
    (hjlo : 1 ≤ j.val) (hjhi : j.val + 1 < L)
    (hd : i.val + 2 ≤ j.val ∨ j.val + 2 ≤ i.val) :
    Commute (fullFlipTerm i) (fullFlipTerm j) := by
  have hnext : (next j).val = j.val + 1 := by
    rw [next_value, ite_eq_right (by omega)]
  have hprev : (previous j).val = j.val - 1 := by
    rw [previous_value, ite_eq_right (by omega)]
  apply fullFlipTerm_commute_of_nonNeighbor
  · intro he
    have := congrArg Fin.val he
    omega
  · intro he
    have he' := congrArg Fin.val he
    rw [hprev] at he'
    omega
  · intro he
    have he' := congrArg Fin.val he
    rw [hnext] at he'
    omega

theorem cut_flip_terms_commute_of_separation (hL : 73 ≤ L) {i j : Site L}
    (hjlo : 1 ≤ j.val) (hjhi : j.val ≤ 71)
    (hd : i.val + 2 ≤ j.val ∨ j.val + 2 ≤ i.val) :
    Commute (fullFlipTerm i) (fullFlipTerm j) :=
  cut_interior_flip_terms_commute_of_separation hjlo (by omega) hd

private theorem commute_cut_terms_of_separation (hL : 76 ≤ L) {i j : Site L}
    (hjlo : 1 ≤ j.val) (hjhi : j.val ≤ 71)
    (hd : i.val + 2 ≤ j.val ∨ j.val + 2 ≤ i.val) :
    Commute (realtimeGenerator (fullFlipTerm i)) (realtimeGenerator (fullFlipTerm j)) :=
  ((cut_flip_terms_commute_of_separation (by omega) hjlo hjhi hd).smul_right
    (-Complex.I)).smul_left (-Complex.I)

private def cutCoordinate (reverse : Bool) (i : ℕ) : ℕ := if reverse then 72 - i else i

private def sideCenters (L : ℕ) (reverse : Bool) (n : ℕ) : Finset (Site L) :=
  (centersIn L 0 72).filter fun i =>
    37 - n ≤ cutCoordinate reverse i.val ∧ cutCoordinate reverse i.val ≤ 71

private theorem mem_sideCenters {reverse : Bool} {n : ℕ} {i : Site L} :
    i ∈ sideCenters L reverse n ↔
      i.val ≤ 72 ∧ 37 - n ≤ cutCoordinate reverse i.val ∧ cutCoordinate reverse i.val ≤ 71 := by
  simp [sideCenters]

private theorem sideCenters_36 (reverse : Bool) :
    sideCenters L reverse 36 = centersIn L 1 71 := by
  ext i
  rw [mem_sideCenters, mem_centersIn]
  cases reverse <;> simp only [cutCoordinate, Bool.false_eq_true, ite_false, ite_true] <;> omega

private def sideSite (hL : 76 ≤ L) (reverse : Bool) (n : ℕ) : Site L :=
  cutSite hL (cutCoordinate reverse (36 - n)) (by
    cases reverse <;> simp [cutCoordinate]
    all_goals omega)

private theorem sideSite_coordinate (hL : 76 ≤ L) (reverse : Bool) (n : ℕ) :
    cutCoordinate reverse (sideSite hL reverse n).val = 36 - n := by
  cases reverse <;> simp [sideSite, cutSite, cutCoordinate]
  omega

private theorem sideCenters_succ (hL : 76 ≤ L) (reverse : Bool) {n : ℕ} (hn : n ≤ 36) :
    sideCenters L reverse (n + 1) = insert (sideSite hL reverse n) (sideCenters L reverse n) := by
  ext i
  rw [Finset.mem_insert, mem_sideCenters, mem_sideCenters]
  have hSide : (sideSite hL reverse n).val ≤ 72 := by
    cases reverse <;> simp [sideSite, cutSite, cutCoordinate]
    all_goals omega
  constructor
  · intro hi
    by_cases h : cutCoordinate reverse i.val = 36 - n
    · left
      apply Fin.ext
      have he := sideSite_coordinate hL reverse n
      cases reverse <;> simp only [cutCoordinate, Bool.false_eq_true, ite_false, ite_true] at h he
      all_goals omega
    · right
      omega
  · rintro (rfl | hi)
    · rw [sideSite_coordinate]
      omega
    · omega

private theorem sideSite_notMem (hL : 76 ≤ L) (reverse : Bool) {n : ℕ} (hn : n ≤ 36) :
    sideSite hL reverse n ∉ sideCenters L reverse n := by
  rw [mem_sideCenters, sideSite_coordinate]
  omega

private theorem sideCenters_saturated (reverse : Bool) {n : ℕ} (hn : 36 < n) :
    sideCenters L reverse (n + 1) = sideCenters L reverse n := by
  ext i
  rw [mem_sideCenters, mem_sideCenters]
  omega

private def sideIncrement (hL : 76 ≤ L) (reverse : Bool) (n : ℕ) : FullMatrix L :=
  if n ≤ 36 then -realtimeGenerator (fullFlipTerm (sideSite hL reverse n)) else 0

private theorem sideGenerator_step (hL : 76 ≤ L) (reverse : Bool) (n : ℕ) :
    cutGenerator (sideCenters L reverse n) - cutGenerator (sideCenters L reverse (n + 1)) =
      sideIncrement hL reverse n := by
  by_cases hn : n ≤ 36
  · rw [sideCenters_succ hL reverse hn]
    simp only [cutGenerator, Finset.sum_insert (sideSite_notMem hL reverse hn),
      sideIncrement, ite_eq_left hn]
    abel
  · rw [sideCenters_saturated reverse (by omega : 36 < n)]
    simp [sideIncrement, hn]

private theorem sideIncrement_norm_le (hL : 76 ≤ L) (reverse : Bool) (n : ℕ) :
    ‖sideIncrement hL reverse n‖ ≤ 1 := by
  unfold sideIncrement
  split
  · simpa [realtimeGenerator, norm_smul] using fullFlipTerm_norm_le (by omega : 2 ≤ L)
      (sideSite hL reverse n)
  · simp

private theorem sideIncrement_commute_generator (hL : 76 ≤ L) (reverse : Bool) (n : ℕ) :
    Commute (sideIncrement hL reverse (n + 1)) (cutGenerator (sideCenters L reverse n)) := by
  unfold sideIncrement
  split
  · rename_i hn
    simp only [cutGenerator]
    apply Commute.sum_right
    intro j hj
    apply Commute.neg_left
    have hj' := mem_sideCenters.mp hj
    have hcoord := sideSite_coordinate hL reverse (n + 1)
    have hsep : (sideSite hL reverse (n + 1)).val + 2 ≤ j.val ∨
        j.val + 2 ≤ (sideSite hL reverse (n + 1)).val := by
      cases reverse <;> simp only [cutCoordinate, Bool.false_eq_true, ite_false, ite_true] at hj' hcoord
      all_goals omega
    have hvalid : 1 ≤ j.val ∧ j.val ≤ 71 := by
      cases reverse <;> simp only [cutCoordinate, Bool.false_eq_true, ite_false, ite_true] at hj'
      all_goals omega
    exact commute_cut_terms_of_separation hL hvalid.1 hvalid.2 hsep
  · exact Commute.zero_left _

private theorem sideIncrement_commute_vacancy (hL : 76 ≤ L) (reverse : Bool) (n : ℕ) :
    Commute (sideIncrement hL reverse (n + 1)) (siteVacancy (cutSite hL 36 (by decide))) := by
  unfold sideIncrement
  split
  · have hcoord := sideSite_coordinate hL reverse (n + 1)
    have hne : sideSite hL reverse (n + 1) ≠ cutSite hL 36 (by decide) := by
      intro he
      rw [he] at hcoord
      cases reverse <;> simp [cutSite, cutCoordinate] at hcoord <;> omega
    exact ((fullFlipTerm_siteVacancy_commute hne).smul_left (-Complex.I)).neg_left
  · exact Commute.zero_left _

private theorem side_generator_diff_bound (hL : 76 ≤ L) (reverse : Bool) (n : ℕ) (t : ℝ)
    (ht : 0 ≤ t) :
    let P := siteVacancy (cutSite hL 36 (by decide))
    ‖matrixConjugation (cutGenerator (sideCenters L reverse n)) t P -
      matrixConjugation (cutGenerator (sideCenters L reverse (n + 1))) t P‖ ≤
      (2 * t) ^ (n + 1) / ((n + 1)! : ℕ) := by
  let P := siteVacancy (cutSite hL 36 (by decide))
  refine (matrixConjugation_boundary_chain (fun k => cutGenerator (sideCenters L reverse k))
    (sideIncrement hL reverse) P (fun k => cutGenerator_skew (by omega) _)
    (sideGenerator_step hL reverse) (sideIncrement_norm_le hL reverse)
    (sideIncrement_commute_generator hL reverse) (sideIncrement_commute_vacancy hL reverse)
    n t ht).trans ?_
  have hP := siteVacancy_norm_le (cutSite hL 36 (by decide))
  calc
    ‖P‖ * (2 * t) ^ (n + 1) / ((n + 1)! : ℕ) ≤
        1 * (2 * t) ^ (n + 1) / ((n + 1)! : ℕ) := by gcongr
    _ = _ := by rw [one_mul]

set_option maxHeartbeats 1000000 in
private theorem adjacent_omitted_term_bound (hL : 76 ≤ L) (reverse : Bool) (t : ℝ)
    (ht : 0 ≤ t) :
    let P := siteVacancy (cutSite hL 36 (by decide))
    let Y := cutGenerator (centersIn L 1 71)
    let B := realtimeGenerator (fullFlipTerm (sideSite hL reverse 36))
    ‖operatorCommutator B (matrixConjugation Y t P)‖ ≤ 2 * (2 * t) ^ 36 / (36 ! : ℕ) := by
  let P := siteVacancy (cutSite hL 36 (by decide))
  let Y := cutGenerator (centersIn L 1 71)
  let B := realtimeGenerator (fullFlipTerm (sideSite hL reverse 36))
  let Z := cutGenerator (sideCenters L reverse 35)
  have hstep : sideIncrement hL reverse 36 = -B := by
    unfold sideIncrement
    rw [ite_eq_left (by decide : 36 ≤ 36)]
  have hZ : Commute B Z := by
    have h := sideIncrement_commute_generator hL reverse 35
    change Commute (sideIncrement hL reverse 36) Z at h
    rw [hstep] at h
    simpa only [neg_neg] using h.neg_left
  have hP : Commute B P := by
    have h := sideIncrement_commute_vacancy hL reverse 35
    change Commute (sideIncrement hL reverse 36) P at h
    rw [hstep] at h
    simpa only [neg_neg] using h.neg_left
  have hB : ‖B‖ ≤ 1 := by
    simpa [B, realtimeGenerator, norm_smul] using fullFlipTerm_norm_le
      (by omega : 2 ≤ L) (sideSite hL reverse 36)
  have hdiff := side_generator_diff_bound hL reverse 35 t ht
  dsimp only at hdiff
  rw [show 35 + 1 = 36 by decide, sideCenters_36] at hdiff
  change ‖matrixConjugation Z t P - matrixConjugation Y t P‖ ≤
    (2 * t) ^ 36 / (36 ! : ℕ) at hdiff
  change ‖operatorCommutator B (matrixConjugation Y t P)‖ ≤ _
  calc
    _ ≤ (2 * ‖B‖) * ‖matrixConjugation Y t P - matrixConjugation Z t P‖ :=
      boundary_commutator_le B Y Z P hZ hP t
    _ ≤ (2 * 1) * ((2 * t) ^ 36 / (36 ! : ℕ)) := by rw [norm_sub_rev]; gcongr
    _ = _ := by ring

theorem omitted_bare_commutator_of_adjacent (hL : 76 ≤ L) {m : ℕ} (hm : 2 ≤ m) (hm' : m ≤ 72)
    (j : Site L) (hj : j.val < m) (t a b : ℝ)
    (hleft : let W := matrixConjugation (cutGenerator (centersIn L 1 (m - 1))) t (siteVacancy j)
      ‖operatorCommutator (realtimeGenerator (fullFlipTerm (cutSite hL 0 (by decide)))) W‖ ≤ a)
    (hright : let W := matrixConjugation (cutGenerator (centersIn L 1 (m - 1))) t (siteVacancy j)
      ‖operatorCommutator (realtimeGenerator (fullFlipTerm (cutSite hL m hm'))) W‖ ≤ b) :
    let P := siteVacancy j
    let Y := cutGenerator (centersIn L 1 (m - 1))
    ‖operatorCommutator (realtimeGenerator (fullPXP L) - Y) (matrixConjugation Y t P)‖ ≤ a + b := by
  let P := siteVacancy j
  let Y := cutGenerator (centersIn L 1 (m - 1))
  let W := matrixConjugation Y t P
  let F (i : Site L) := realtimeGenerator (fullFlipTerm i)
  let i₀ := cutSite hL 0 (by decide)
  let im := cutSite hL m hm'
  let far := centersIn L (m + 1) (L - 1)
  have hrem : (Finset.univ : Finset (Site L)) \ centersIn L 1 (m - 1) = insert i₀ (insert im far) := by
    ext i
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, mem_centersIn, Finset.mem_insert, far]
    have hi := i.isLt
    have hz : i = i₀ ↔ i.val = 0 := Fin.ext_iff
    have hs : i = im ↔ i.val = m := Fin.ext_iff
    rw [hz, hs]
    omega
  have h0 : i₀ ∉ insert im far := by
    simp only [Finset.mem_insert, mem_centersIn, i₀, im, far, cutSite, Fin.ext_iff]
    omega
  have hfar_mem : im ∉ far := by simp [im, far, cutSite]
  have hdecomp : realtimeGenerator (fullPXP L) - Y =
      F i₀ + F im + cutGenerator far := by
    have h := Finset.sum_sdiff (f := F) (Finset.subset_univ (centersIn L 1 (m - 1)))
    rw [hrem, Finset.sum_insert h0, Finset.sum_insert hfar_mem] at h
    have hsum : realtimeGenerator (fullPXP L) = ∑ i : Site L, F i := by
      simp only [realtimeGenerator, fullPXP, Finset.smul_sum, F]
    rw [hsum, ← h]
    change F i₀ + (F im + cutGenerator far) + Y - Y = _
    abel
  have hfar : Commute (cutGenerator far) W := by
    apply commute_matrixConjugation
    · unfold cutGenerator
      apply Commute.sum_left
      intro i hi
      change Commute (F i) (∑ j ∈ centersIn L 1 (m - 1), F j)
      apply Commute.sum_right
      intro j hj
      have hi' := mem_centersIn.mp hi
      have hj' := mem_centersIn.mp hj
      exact commute_cut_terms_of_separation hL hj'.1 (by omega) (Or.inr (by omega))
    · unfold cutGenerator
      apply Commute.sum_left
      intro i hi
      have hi' := mem_centersIn.mp hi
      have hne : i ≠ j := by
        intro he
        rw [he] at hi'
        omega
      exact (fullFlipTerm_siteVacancy_commute hne).smul_left (-Complex.I)
  change ‖operatorCommutator (F i₀) W‖ ≤ a at hleft
  change ‖operatorCommutator (F im) W‖ ≤ b at hright
  change ‖operatorCommutator (realtimeGenerator (fullPXP L) - Y) W‖ ≤ _
  rw [hdecomp, operatorCommutator_add_left, operatorCommutator_add_left,
    show operatorCommutator (cutGenerator far) W = 0 from sub_eq_zero.mpr hfar.eq, add_zero]
  exact (norm_add_le _ _).trans (add_le_add hleft hright)

theorem omitted_bare_commutator_bound (hL : 76 ≤ L) (t : ℝ) (ht : 0 ≤ t) :
    let P := siteVacancy (cutSite hL 36 (by decide))
    let Y := cutGenerator (centersIn L 1 71)
    ‖operatorCommutator (realtimeGenerator (fullPXP L) - Y) (matrixConjugation Y t P)‖ ≤
      4 * (2 * t) ^ 36 / (36 ! : ℕ) := by
  have h := omitted_bare_commutator_of_adjacent hL (m := 72) (by decide) (by decide)
    (cutSite hL 36 (by decide)) (by change 36 < 72; decide) t _ _
    (adjacent_omitted_term_bound hL false t ht) (adjacent_omitted_term_bound hL true t ht)
  exact h.trans_eq (by ring)

end PXP


open Set Matrix
open scoped Classical Matrix.Norms.L2Operator

noncomputable section
namespace PXP

variable {L : ℕ}

theorem card_cut_sites {m : ℕ} (hm : m < L) : (centersIn L 0 m).card = m + 1 := by
  let e : Fin (m + 1) ↪ Site L :=
    ⟨fun i => ⟨i.val, by have := i.isLt; omega⟩,
      fun i j h => Fin.ext (congrArg (fun k : Site L => k.val) h)⟩
  have he : centersIn L 0 m = Finset.univ.map e := by
    ext i
    rw [mem_centersIn, Finset.mem_map]
    constructor
    · intro hi
      exact ⟨⟨i.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · rintro ⟨j, _, rfl⟩
      exact ⟨Nat.zero_le _, by have := j.isLt; change j.val ≤ m; omega⟩
  rw [he, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private theorem cut_support_contains_flip {m : ℕ} (hm : m < L) {i : Site L}
    (hi : i ∈ centersIn L 1 (m - 1)) : flipSupport i ⊆ centersIn L 0 m := by
  obtain ⟨hlo, hhi⟩ := mem_centersIn.mp hi
  intro j hj
  simp only [flipSupport, Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl | rfl
  · rw [mem_centersIn, previous_value, ite_eq_right (by omega)]
    omega
  · rw [mem_centersIn]
    omega
  · rw [mem_centersIn, next_value, ite_eq_right (by omega)]
    omega

theorem cutGenerator_supported {m : ℕ} (hm : m < L) :
    cutGenerator (centersIn L 1 (m - 1)) ∈ PXPRegion.regionAlgebra (centersIn L 0 m) := by
  let S := centersIn L 0 m
  apply (PXPRegion.regionAlgebra S).sum_mem
  intro i hi
  exact (PXPRegion.regionAlgebra S).smul_mem
    (PXPRegion.regionAlgebra_mono (cut_support_contains_flip hm hi) (fullFlipTerm_in_region i))
    (-Complex.I)

theorem siteVacancy_supported {S : Finset (Site L)} {i : Site L} (hi : i ∈ S) :
    siteVacancy i ∈ PXPRegion.regionAlgebra S := by
  apply PXPRegion.mem_of_regionEntries
  constructor
  · intro x y hx
    have hn : x ≠ y := fun e => hx (fun j _ => congrFun e j)
    simp [siteVacancy, hn]
  · intro x y x' y' hx hy hxy hxy'
    have he : x = y ↔ x' = y' := by
      constructor <;> intro h <;> funext j
      · by_cases hj : j ∈ S
        · rw [← hx j hj, ← hy j hj, h]
        · exact hxy' j hj
      · by_cases hj : j ∈ S
        · rw [hx j hj, hy j hj, h]
        · exact hxy j hj
    simp only [siteVacancy, Matrix.diagonal_apply, he, hx i hi]

private theorem cutVacancy_conjugation_supported {m : ℕ} (hm : m < L) {i : Site L}
    (hi : i.val ≤ m) (u : ℝ) :
    matrixConjugation (cutGenerator (centersIn L 1 (m - 1))) u
      (siteVacancy i) ∈ PXPRegion.regionAlgebra (centersIn L 0 m) := by
  have hmem : i ∈ centersIn L 0 m := mem_centersIn.mpr ⟨Nat.zero_le _, hi⟩
  exact matrixConjugation_exp_mem _ _ (cutGenerator_supported hm) (siteVacancy_supported hmem) u

private theorem local_deformation_commutator_bound (terms : Interaction L) (S : Finset (Site L))
    (A : FullMatrix L) (hA : A ∈ PXPRegion.regionAlgebra S) :
    ‖operatorCommutator (realtimeGenerator (deformation terms)) A‖ ≤
      (2 * ‖A‖) * ((S.card : ℝ) * interactionNorm terms) := by
  let F (B : Finset (Site L)) := realtimeGenerator (onChain (terms B))
  let overlap := (Finset.univ : Finset (Finset (Site L))).filter (fun B => ¬ Disjoint B S)
  have hsum : operatorCommutator (realtimeGenerator (deformation terms)) A =
      ∑ B : Finset (Site L), operatorCommutator (F B) A := by
    simp only [realtimeGenerator, deformation, Finset.smul_sum, operatorCommutator_sum_left, F]
  have htrim : (∑ B : Finset (Site L), operatorCommutator (F B) A) =
      ∑ B ∈ overlap, operatorCommutator (F B) A := by
    unfold overlap
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro B _
    by_cases hB : Disjoint B S
    · rw [ite_eq_right (not_not_intro hB)]
      exact sub_eq_zero.mpr ((PXPRegion.regionAlgebra_commute_of_disjoint hB
        (onChain_in_region B (terms B)) hA).smul_left (-Complex.I)).eq
    · rw [ite_eq_left hB]
  rw [hsum, htrim]
  calc
    _ ≤ ∑ B ∈ overlap, ‖operatorCommutator (F B) A‖ := norm_sum_le _ _
    _ ≤ ∑ B ∈ overlap, (2 * ‖A‖) * ‖terms B‖ := by
      apply Finset.sum_le_sum
      intro B _
      have hf : ‖F B‖ ≤ ‖terms B‖ := by
        simpa [F, realtimeGenerator, norm_smul] using norm_onChain_le (terms B)
      calc
        _ ≤ (2 * ‖F B‖) * ‖A‖ := operatorCommutator_norm_le _ _
        _ = (2 * ‖A‖) * ‖F B‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hf (by positivity)
    _ = (2 * ‖A‖) * ∑ B ∈ overlap, ‖terms B‖ := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_overlapping_local_norms_le terms S) (by positivity)

theorem cut_deformation_commutator_bound {m : ℕ} (hm : m < L) (hL : 2 ≤ L) {i : Site L}
    (hi : i.val ≤ m) (terms : Interaction L) (u : ℝ) :
    let P := siteVacancy i
    let Y := cutGenerator (centersIn L 1 (m - 1))
    ‖operatorCommutator (realtimeGenerator (deformation terms)) (matrixConjugation Y u P)‖ ≤
      2 * ((m + 1 : ℕ) : ℝ) * interactionNorm terms := by
  let P := siteVacancy i
  let Y := cutGenerator (centersIn L 1 (m - 1))
  let A := matrixConjugation Y u P
  let S := centersIn L 0 m
  have hs := sum_overlapping_local_norms_le terms S
  have hε : 0 ≤ (S.card : ℝ) * interactionNorm terms :=
    (Finset.sum_nonneg fun B _ => norm_nonneg (terms B)).trans hs
  have hA : ‖A‖ ≤ 1 :=
    (matrixConjugation_contractive Y P (cutGenerator_skew hL _) u).trans
      (siteVacancy_norm_le _)
  have hc : (S.card : ℝ) = ((m + 1 : ℕ) : ℝ) := by exact_mod_cast card_cut_sites hm
  calc
    _ ≤ (2 * ‖A‖) * ((S.card : ℝ) * interactionNorm terms) :=
      local_deformation_commutator_bound terms S A (cutVacancy_conjugation_supported hm hi u)
    _ ≤ (2 * 1) * ((S.card : ℝ) * interactionNorm terms) := by gcongr
    _ = _ := by rw [hc]; ring

theorem cut_parent_conjugation_diff_of_bare {m : ℕ} (hm : m < L) (hL : 2 ≤ L) {i : Site L}
    (hi : i.val ≤ m) (r : ℕ) (terms : Interaction L) (ha : IsAdmissible r terms) (t : ℝ) (ht : 0 ≤ t)
    (bare speed : ℝ → ℝ) (hzero : bare 0 = 0) (hderiv : ∀ u, HasDerivAt bare (speed u) u)
    (hspeed : ∀ u, 0 ≤ u →
      let P := siteVacancy i
      let Y := cutGenerator (centersIn L 1 (m - 1))
      ‖operatorCommutator (realtimeGenerator (fullPXP L) - Y) (matrixConjugation Y u P)‖ ≤ speed u) :
    let P := siteVacancy i
    let Y := cutGenerator (centersIn L 1 (m - 1))
    let X := realtimeGenerator (fullPXP L + deformation terms)
    ‖matrixConjugation Y t P - matrixConjugation X t P‖ ≤
      bare t + 2 * t * ((m + 1 : ℕ) : ℝ) * interactionNorm terms := by
  let P := siteVacancy i
  let Y := cutGenerator (centersIn L 1 (m - 1))
  let X := realtimeGenerator (fullPXP L + deformation terms)
  have hSkew : star X = -X := by
    apply realtimeGenerator_skew
    apply Matrix.IsHermitian.add _ (deformation_isHermitian r terms ha)
    change star (∑ j : Site L, fullFlipTerm j) = ∑ j : Site L, fullFlipTerm j
    rw [star_sum]
    exact Finset.sum_congr rfl fun j _ => (fullFlipTerm_isHermitian hL j).eq
  let C := 2 * ((m + 1 : ℕ) : ℝ) * interactionNorm terms
  let b (u : ℝ) := bare u + C * u
  have hb (u : ℝ) : HasDerivAt b (speed u + C) u := by
    have hlinear : HasDerivAt (fun v : ℝ => C * v) C u := by
      simpa using (hasDerivAt_id u).const_mul C
    exact (hderiv u).add hlinear
  have hc (u : ℝ) (hu : 0 ≤ u) :
      ‖operatorCommutator (Y - X) (matrixConjugation Y u P)‖ ≤
        speed u + C := by
    let A := matrixConjugation Y u P
    have he : X - Y =
        (realtimeGenerator (fullPXP L) - Y) + realtimeGenerator (deformation terms) := by
      simp only [X, realtimeGenerator, smul_add]
      abel
    change ‖operatorCommutator (Y - X) A‖ ≤ _
    rw [operatorCommutator_sub_left, norm_sub_rev, ← operatorCommutator_sub_left,
      he, operatorCommutator_add_left]
    exact (norm_add_le _ _).trans (add_le_add (hspeed u hu) (cut_deformation_commutator_bound hm hL hi terms u))
  have h := matrixConjugation_diff_le X Y P ht b
    (fun u => speed u + C) (by simp [b, hzero]) hb
    (fun u hu => (matrixConjugation_contractive X _ hSkew _).trans (hc u hu.1))
  refine h.trans_eq ?_
  dsimp [b, C]
  ring

theorem cut_parent_conjugation_diff_bound (hL : 76 ≤ L) (r : ℕ) (terms : Interaction L)
    (ha : IsAdmissible r terms) (t : ℝ) (ht : 0 ≤ t) :
    let P := siteVacancy (cutSite hL 36 (by decide))
    let Y := cutGenerator (centersIn L 1 71)
    let X := realtimeGenerator (fullPXP L + deformation terms)
    ‖matrixConjugation Y t P - matrixConjugation X t P‖ ≤
      2 * (2 * t) ^ 37 / (37 ! : ℕ) + 2 * t * 73 * interactionNorm terms := by
  refine cut_parent_conjugation_diff_of_bare (m := 72) (by omega) (by omega)
    (i := cutSite hL 36 (by decide)) (by change 36 ≤ 72; decide) r terms ha t ht
    (fun u => 2 * (2 * u) ^ 37 / (37 ! : ℕ)) (fun u => 4 * (2 * u) ^ 36 / (36 ! : ℕ))
    (by simp) ?_ (omitted_bare_commutator_bound hL)
  intro u
  convert hasDerivAt_factorial_bound 36 2 u using 1
  norm_num

end PXP


open Matrix
open scoped Classical Matrix.Norms.L2Operator

noncomputable section
namespace PXP

variable {K L : ℕ}

private def cutIndex (hK : 2 ≤ K) (hKL : K ≤ L) : Site K ≃ ↥(centersIn L 0 (K - 1)) where
  toFun j := ⟨⟨j.val, by have := j.isLt; omega⟩, mem_centersIn.mpr ⟨Nat.zero_le _, by
    have := j.isLt
    change j.val ≤ (K - 1)
    omega⟩⟩
  invFun i := ⟨i.val.val, by have := (mem_centersIn.mp i.property).2; omega⟩
  left_inv j := Fin.ext rfl
  right_inv i := Subtype.ext (Fin.ext rfl)

private def cutConfigs (hK : 2 ≤ K) (hKL : K ≤ L) :
    Configuration K ≃ LocalConfiguration (centersIn L 0 (K - 1)) where
  toFun x i := x ((cutIndex hK hKL).symm i)
  invFun y j := y (cutIndex hK hKL j)
  left_inv x := by funext j; simp
  right_inv y := by funext i; simp

private def cutRestrict (hK : 2 ≤ K) (hKL : K ≤ L) (x : Configuration L) : Configuration K :=
  fun j => x (cutIndex hK hKL j).val

private def cutExtend (hK : 2 ≤ K) (hKL : K ≤ L) : FullMatrix K →ₐ[ℂ] FullMatrix L :=
  (PXPRegion.regionExtend (centersIn L 0 (K - 1)) (σ := Bool)).toAlgHom.comp
    (Matrix.reindexAlgEquiv ℂ ℂ (cutConfigs hK hKL)).toAlgHom

private theorem cutExtend_entry (hK : 2 ≤ K) (hKL : K ≤ L) (A : FullMatrix K) (x y : Configuration L) :
    cutExtend hK hKL A x y =
      if ∀ j ∉ centersIn L 0 (K - 1), x j = y j then A (cutRestrict hK hKL x) (cutRestrict hK hKL y) else 0 := by
  change PXPRegion.regionExtend (centersIn L 0 (K - 1))
    (Matrix.reindexAlgEquiv ℂ ℂ (cutConfigs hK hKL) A) x y = _
  rw [regionExtend_eq_onChain, onChain]
  rfl

private theorem cutRestrict_eq_iff (hK : 2 ≤ K) (hKL : K ≤ L) {x y : Configuration L}
    (he : ∀ j ∉ centersIn L 0 (K - 1), x j = y j) : cutRestrict hK hKL x = cutRestrict hK hKL y ↔ x = y := by
  refine ⟨fun h => ?_, fun h => congrArg (cutRestrict hK hKL) h⟩
  funext j
  by_cases hj : j ∈ centersIn L 0 (K - 1)
  · obtain ⟨k, hk⟩ := (cutIndex hK hKL).surjective ⟨j, hj⟩
    have heq := congrFun h k
    simp only [cutRestrict, hk] at heq
    exact heq
  · exact he j hj

private theorem cutRestrict_flipAt (hK : 2 ≤ K) (hKL : K ≤ L) (y : Configuration L) (i : Site K) :
    cutRestrict hK hKL (flipAt y (cutIndex hK hKL i).val) = flipAt (cutRestrict hK hKL y) i := by
  funext j
  by_cases hji : j = i
  · subst j
    simp only [cutRestrict, flipAt_same]
  · have hn : (cutIndex hK hKL j).val ≠ (cutIndex hK hKL i).val :=
      fun h => hji ((cutIndex hK hKL).injective (Subtype.ext h))
    change flipAt y (cutIndex hK hKL i).val (cutIndex hK hKL j).val = flipAt (cutRestrict hK hKL y) i j
    rw [flipAt_other y hn, flipAt_other _ hji]
    rfl

private theorem cutExtend_flipTerm (hK : 2 ≤ K) (hKL : K ≤ L) (i : Site K) (hi : i ∈ centersIn K 1 (K - 2)) :
    cutExtend hK hKL (fullFlipTerm i) = fullFlipTerm (cutIndex hK hKL i).val := by
  have h := mem_centersIn.mp hi
  let j := (cutIndex hK hKL i).val
  have hj : j.val = i.val := rfl
  have hp : (cutIndex hK hKL (previous i)).val = previous j := by
    apply Fin.ext
    change (previous i).val = (previous j).val
    rw [previous_value, previous_value, hj, ite_eq_right (by omega), ite_eq_right (by omega)]
  have hn : (cutIndex hK hKL (next i)).val = next j := by
    apply Fin.ext
    change (next i).val = (next j).val
    rw [next_value, next_value, hj, ite_eq_right (by omega), ite_eq_right (by omega)]
  ext x y
  rw [cutExtend_entry]
  have hcan : canFlip (cutRestrict hK hKL y) i ↔ canFlip y j := by
    simp only [canFlip, cutRestrict, hp, hn]
  change _ = fullFlipTerm j x y
  split
  · rename_i he
    have hxy : ∀ k ∉ centersIn L 0 (K - 1), x k = flipAt y j k := by
      intro k hk
      have hne : k ≠ j := fun e => hk (e.symm ▸ (cutIndex hK hKL i).property)
      rw [flipAt_other _ hne]
      exact he k hk
    have hf := cutRestrict_eq_iff hK hKL hxy
    rw [cutRestrict_flipAt hK hKL y i] at hf
    simp only [fullFlipTerm, hcan, hf]
  · rename_i he
    have hne : x ≠ flipAt y j := by
      intro hxy
      apply he
      intro k hk
      have hne : k ≠ j := fun e => hk (e.symm ▸ (cutIndex hK hKL i).property)
      rw [hxy, flipAt_other _ hne]
    simp only [fullFlipTerm, hne, and_false, ite_false]

private theorem cutExtend_cutGenerator (hK : 2 ≤ K) (hKL : K ≤ L) :
    cutExtend hK hKL (cutGenerator (centersIn K 1 (K - 2))) = cutGenerator (centersIn L 1 (K - 2)) := by
  let e : Site K ↪ Site L := (cutIndex hK hKL).toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
  have he : centersIn L 1 (K - 2) = (centersIn K 1 (K - 2)).map e := by
    ext i
    rw [mem_centersIn, Finset.mem_map]
    constructor
    · intro hi
      let j : Site K := ⟨i.val, by omega⟩
      exact ⟨j, mem_centersIn.mpr hi, Fin.ext rfl⟩
    · rintro ⟨j, hj, rfl⟩
      change 1 ≤ j.val ∧ j.val ≤ (K - 2)
      exact mem_centersIn.mp hj
  rw [he]
  simp only [cutGenerator, map_sum, Finset.sum_map]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [realtimeGenerator, map_smul, cutExtend_flipTerm hK hKL i hi]
  rfl

private theorem cutExtend_siteVacancy (hK : 2 ≤ K) (hKL : K ≤ L) (i : Site K) :
    cutExtend hK hKL (siteVacancy i) = siteVacancy (cutIndex hK hKL i).val := by
  ext x y
  rw [cutExtend_entry]
  split
  · rename_i he
    by_cases hxy : x = y
    · subst y
      by_cases hbit : x (cutIndex hK hKL i).val = false <;>
        simp [siteVacancy, cutRestrict, hbit]
    · have hn : cutRestrict hK hKL x ≠ cutRestrict hK hKL y :=
        fun h => hxy ((cutRestrict_eq_iff hK hKL he).mp h)
      simp [siteVacancy, hxy, hn]
  · rename_i he
    have hn : x ≠ y := fun e => he (fun k _ => congrFun e k)
    simp [siteVacancy, hn]

private theorem cutExtend_matrixFlow (hK : 2 ≤ K) (hKL : K ≤ L) (A : FullMatrix K) (t : ℝ) :
    cutExtend hK hKL (matrixFlow A t) = matrixFlow (cutExtend hK hKL A) t := by
  let f := cutExtend hK hKL
  have hf : Continuous f := f.toLinearMap.continuous_of_finiteDimensional
  have hs := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) ((t : ℂ) • A)).map f.toAddMonoidHom hf
  change HasSum (fun n : ℕ => f ((↑n.factorial : ℂ)⁻¹ • ((t : ℂ) • A) ^ n))
    (f (NormedSpace.exp ((t : ℂ) • A))) at hs
  simp only [map_smul, map_pow] at hs
  exact hs.unique (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) ((t : ℂ) • f A))

theorem finite_cut_vacancy_independent_of_ring (hK : 2 ≤ K) (hKL : K ≤ L)
    (j : Site K) (t : ℝ) :
    let large := evenSpinEmbed L (fun _ => true)
    let small := evenSpinEmbed K (fun _ => true)
    matrixConjugation (cutGenerator (centersIn L 1 (K - 2))) t
        (siteVacancy ⟨j.val, j.isLt.trans_le hKL⟩) large large =
      matrixConjugation (cutGenerator (centersIn K 1 (K - 2))) t
        (siteVacancy j) small small := by
  let A := cutGenerator (centersIn K 1 (K - 2))
  let P := siteVacancy j
  have he : cutExtend hK hKL (matrixConjugation A t P) =
      matrixConjugation (cutGenerator (centersIn L 1 (K - 2))) t
        (siteVacancy (cutIndex hK hKL j).val) := by
    simp only [matrixConjugation, map_mul, cutExtend_matrixFlow, A, P,
      cutExtend_cutGenerator, cutExtend_siteVacancy]
  have hr : cutRestrict hK hKL (evenSpinEmbed L (fun _ => true)) = evenSpinEmbed K (fun _ => true) := by
    funext i
    rfl
  change matrixConjugation (cutGenerator (centersIn L 1 (K - 2))) t
      (siteVacancy (cutIndex hK hKL j).val) _ _ = _
  rw [← he, cutExtend_entry, hr]
  simp [A, P]

theorem cut_vacancy_independent_of_ring (hL : 76 ≤ L) (t : ℝ) :
    let large := evenSpinEmbed L (fun _ => true)
    let small := evenSpinEmbed 73 (fun _ => true)
    matrixConjugation (cutGenerator (centersIn L 1 71)) t
        (siteVacancy (cutSite hL 36 (by decide))) large large =
      matrixConjugation (cutGenerator (centersIn 73 1 71)) t
        (siteVacancy (36 : Site 73)) small small :=
  finite_cut_vacancy_independent_of_ring (by decide : 2 ≤ 73) (by omega)
    (36 : Site 73) t

end PXP


open Matrix
open scoped Classical Matrix.Norms.L2Operator

noncomputable section
namespace PXP

variable {L : ℕ}

theorem matrix_entry_norm_le {I : Type*} [Fintype I] [DecidableEq I]
    (M : Matrix I I ℂ) (i j : I) : ‖M i j‖ ≤ ‖M‖ := by
  let v := EuclideanSpace.single j (1 : ℂ)
  have h := Matrix.l2_opNorm_mulVec M v
  change ‖WithLp.toLp 2 (M.mulVec (Pi.single j 1))‖ ≤ ‖M‖ * ‖v‖ at h
  rw [Matrix.mulVec_single_one, show ‖v‖ = 1 by simp [v], mul_one] at h
  exact (PiLp.norm_apply_le (WithLp.toLp 2 (M.col j)) i).trans h

private theorem vacancy_preservesBlockade (j : Site L) : PreservesBlockade (siteVacancy j) := by
  intro x y hx
  have hne : x ≠ y.val := fun e => hx (e.symm ▸ y.property)
  simp [siteVacancy, hne]

private theorem vacancy_annihilates_neel (he : Even L) (j : Site L) (hj : j.val % 2 = 0) :
    (restrictBlockade (siteVacancy j)).mulVec (neel L 0) = 0 := by
  rw [neel_eq_basis he, Matrix.mulVec_single_one]
  have hv : (evenNeel he).val j = true :=
    evenSpinEmbed_at_even (fun _ => true) ⟨j, hj⟩
  funext x
  change siteVacancy j x.val (evenNeel he).val = 0
  by_cases hx : x = evenNeel he
  · subst x
    simp [siteVacancy, hv]
  · have hn : x.val ≠ (evenNeel he).val := fun h => hx (Subtype.ext h)
    simp [siteVacancy, hn]

private theorem realtime_revival_annihilates_vacancy (he : Even L) (H : BlockadedMatrix L)
    (j : Site L) (hj : j.val % 2 = 0) (base gap : ℝ) (hgap : 0 < gap)
    (states : Fin (L + 1) → BlockadedConfiguration L → ℂ)
    (energies : ∀ k,
      H.mulVec (states k) = ((base + (k.val : ℝ) * gap : ℝ) : ℂ) • states k)
    (span_eq : Submodule.span ℂ (Set.range states) = cyclicSubspace H (neel L 0)) :
    let t := 2 * Real.pi / gap
    let X := (-Complex.I) • H
    let q := evenNeel he
    matrixConjugation X t (restrictBlockade (siteVacancy j)) q q = 0 := by
  let t := 2 * Real.pi / gap
  let X := (-Complex.I) • H
  let U := matrixFlow X t
  let V := matrixFlow X (-t)
  let P := restrictBlockade (siteVacancy j)
  let z := Complex.exp (-Complex.I * (t : ℂ) * base)
  have hz : z ≠ 0 := Complex.exp_ne_zero _
  have hv := registered_tower_revives H base gap hgap states energies span_eq
  have hU : Matrix.toEuclideanCLM (n := BlockadedConfiguration L) (𝕜 := ℂ) U =
      NormedSpace.exp ((-Complex.I * (t : ℂ)) •
        Matrix.toEuclideanCLM (n := BlockadedConfiguration L) (𝕜 := ℂ) H) := by
    change Matrix.toEuclideanCLM (n := BlockadedConfiguration L) (𝕜 := ℂ)
      (NormedSpace.exp ((t : ℂ) • ((-Complex.I) • H))) = _
    rw [smul_smul, mul_comm (t : ℂ), toEuclideanCLM_exp, map_smul]
  change NormedSpace.exp ((-Complex.I * (t : ℂ)) •
      Matrix.toEuclideanCLM (n := BlockadedConfiguration L) (𝕜 := ℂ) H)
      (WithLp.toLp 2 (neel L 0)) = z • WithLp.toLp 2 (neel L 0) at hv
  rw [← hU] at hv
  have hforward : U.mulVec (neel L 0) = z • neel L 0 := by
    exact congrArg WithLp.ofLp hv
  have hInv : V * U = 1 := imaginaryFlow_inverse X t
  have heq : neel L 0 = z • V.mulVec (neel L 0) := by
    calc
      _ = (V * U).mulVec (neel L 0) := by rw [hInv, Matrix.one_mulVec]
      _ = V.mulVec (U.mulVec (neel L 0)) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = _ := by rw [hforward, Matrix.mulVec_smul]
  have hback : V.mulVec (neel L 0) = z⁻¹ • neel L 0 := by
    symm
    calc
      _ = z⁻¹ • (z • V.mulVec (neel L 0)) := congrArg (z⁻¹ • ·) heq
      _ = _ := by rw [smul_smul, inv_mul_cancel₀ hz, one_smul]
  have hzero : (U * P * V).mulVec (neel L 0) = 0 := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hback, Matrix.mulVec_smul,
      vacancy_annihilates_neel he j hj, smul_zero, Matrix.mulVec_zero]
  rw [neel_eq_basis he, Matrix.mulVec_single_one] at hzero
  exact congrFun hzero (evenNeel he)

theorem full_parent_vacancy_zero_at_revival (hL : 2 ≤ L) (he : Even L) (r : ℕ)
    (terms : Interaction L) (ha : IsAdmissible r terms)
    (j : Site L) (hj : j.val % 2 = 0) (base gap : ℝ) (hgap : 0 < gap)
    (states : Fin (L + 1) → BlockadedConfiguration L → ℂ)
    (energies : ∀ k, (parent terms).mulVec (states k) =
      ((base + (k.val : ℝ) * gap : ℝ) : ℂ) • states k)
    (span_eq : Submodule.span ℂ (Set.range states) = cyclicSubspace (parent terms) (neel L 0)) :
    let t := 2 * Real.pi / gap
    let X := realtimeGenerator (fullPXP L + deformation terms)
    let q := evenSpinEmbed L (fun _ => true)
    matrixConjugation X t (siteVacancy j) q q = 0 := by
  let t := 2 * Real.pi / gap
  let X := realtimeGenerator (fullPXP L + deformation terms)
  have hX : PreservesBlockade X :=
    preservesBlockade_smul (preservesBlockade_add (fullPXP_preservesBlockade hL) ha.2.2) (-Complex.I)
  have hr : restrictBlockade X = (-Complex.I) • parent terms := by
    have hg : restrictBlockade (fullPXP L) = hPXP L := fullPXP_restricts hL
    rw [show X = (-Complex.I) • (fullPXP L + deformation terms) from rfl, restrictBlockade_smul]
    change (-Complex.I) • (restrictBlockade (fullPXP L) + restrictBlockade (deformation terms)) = _
    rw [hg]
    rfl
  have h := realtime_revival_annihilates_vacancy he (parent terms) j hj base gap hgap
    states energies span_eq
  have hf := restrictBlockade_conjugation hX (vacancy_preservesBlockade j) t
  rw [hr] at hf
  change matrixConjugation ((-Complex.I) • parent terms) t (restrictBlockade (siteVacancy j))
    (evenNeel he) (evenNeel he) = 0 at h
  rw [← hf] at h
  exact h

private def conjugationDiagonalReal {I : Type*} [Fintype I] [DecidableEq I]
    (Y P : Matrix I I ℂ) (q : I) (t : ℝ) : ℝ :=
  (matrixConjugation Y t P q q).re

def cutVacancyAt {K : ℕ} (j : Site K) (t : ℝ) : ℝ :=
  conjugationDiagonalReal (cutGenerator (centersIn K 1 (K - 2))) (siteVacancy j)
    (evenSpinEmbed K (fun _ => true)) t

def cutVacancy := cutVacancyAt (36 : Site 73)

private theorem conjugation_diagonal_abs_sub_le {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (Y P : Matrix I I ℂ) (q : I) (hskew : star Y = -Y)
    (hcom : ‖operatorCommutator Y P‖ ≤ 1) (t s : ℝ) :
    |conjugationDiagonalReal Y P q t - conjugationDiagonalReal Y P q s| ≤ |t - s| := by
  unfold conjugationDiagonalReal
  let f (u : ℝ) := matrixConjugation Y u P
  wlog hst : s ≤ t generalizing s t
  · rw [abs_sub_comm (f t q q).re, abs_sub_comm t]
    exact this s t (le_of_not_ge hst)
  have hd (u : ℝ) : HasDerivAt f (matrixConjugation Y u (operatorCommutator Y P)) u := by
    rw [← operatorCommutator_conjugation_self]
    exact matrixConjugation_deriv Y P u
  have hdif : ‖f t - f s‖ ≤ t - s := by
    have h := norm_image_sub_le_of_norm_deriv_le_segment'
      (a := s) (b := t)
      (fun u _ => (hd u).hasDerivWithinAt)
      (fun u _ => (matrixConjugation_contractive Y _ hskew u).trans hcom)
      t ⟨hst, le_rfl⟩
    simpa only [one_mul] using h
  have hentry := matrix_entry_norm_le (f t - f s) q q
  change |(f t q q).re - (f s q q).re| ≤ _
  rw [← Complex.sub_re, abs_of_nonneg (sub_nonneg.mpr hst)]
  exact (Complex.abs_re_le_norm _).trans (hentry.trans hdif)

private theorem cutCenter_commutator_norm_le (S : Finset (Site L)) {j : Site L} (hj : j ∈ S) :
    ‖operatorCommutator (cutGenerator S) (siteVacancy j)‖ ≤ 1 := by
  let P := siteVacancy j
  have hsingle : operatorCommutator (cutGenerator S) P =
      operatorCommutator (realtimeGenerator (fullFlipTerm j)) P := by
    change operatorCommutator (∑ j ∈ S, realtimeGenerator (fullFlipTerm j)) P = _
    rw [operatorCommutator_sum_left]
    apply Finset.sum_eq_single_of_mem _ hj
    intro j _ hne
    exact sub_eq_zero.mpr (((fullFlipTerm_siteVacancy_commute hne).smul_left (-Complex.I)).eq)
  change ‖operatorCommutator (cutGenerator S) P‖ ≤ 1
  rw [hsingle, realtimeGenerator, operatorCommutator_smul_left, norm_smul, norm_neg, Complex.norm_I,
    one_mul]
  exact fullFlipTerm_siteVacancy_commutator_norm_le _

theorem cutVacancyAt_abs_sub_le (hL : 2 ≤ L) {j : Site L} (hj : j ∈ centersIn L 1 (L - 2))
    (t s : ℝ) : |cutVacancyAt j t - cutVacancyAt j s| ≤ |t - s| := by
  unfold cutVacancyAt
  have hskew := cutGenerator_skew hL (centersIn L 1 (L - 2))
  exact conjugation_diagonal_abs_sub_le (I := Configuration L)
    (cutGenerator (centersIn L 1 (L - 2))) (siteVacancy j) (evenSpinEmbed L (fun _ => true))
    hskew (cutCenter_commutator_norm_le _ hj) t s

theorem cutVacancy_abs_sub_le (t s : ℝ) : |cutVacancy t - cutVacancy s| ≤ |t - s| :=
  cutVacancyAt_abs_sub_le (by decide : 2 ≤ 73) (j := (36 : Site 73))
    (mem_centersIn.mpr (by decide)) t s

theorem cutVacancy_interval_of_grid
    (hgrid : ∀ k : ℕ, 568 ≤ k → k ≤ 805 → 1 / 25 ≤ cutVacancy ((k : ℝ) / 128)) :
    ∀ t : ℝ, 568 / 128 ≤ t → t ≤ 805 / 128 → 1 / 50 ≤ cutVacancy t := by
  intro t h₁ h₂
  obtain ⟨k, hk₁, hk₂, hd⟩ := PXPRevival.nearest_grid_point h₁ h₂
  have hs := (cutVacancy_abs_sub_le t ((k : ℝ) / 128)).trans hd
  have hl := (abs_le.mp hs).1
  linarith only [hl, hgrid k hk₁ hk₂]

theorem cutVacancy_interval_of_coarse_grid
    (hgrid : ∀ k : ℕ, 284 ≤ k → k ≤ 403 → 1 / 32 ≤ cutVacancy ((k : ℝ) / 64)) :
    ∀ t : ℝ, 568 / 128 ≤ t → t ≤ 805 / 128 → 1 / 50 ≤ cutVacancy t := by
  intro t h₁ h₂
  obtain ⟨k, hk₁, hk₂, hd⟩ := PXPRevival.nearest_coarse_grid_point h₁ h₂
  have hl := (abs_le.mp ((cutVacancy_abs_sub_le t ((k : ℝ) / 64)).trans hd)).1
  linarith only [hl, hgrid k hk₁ hk₂]

theorem pxp_fixed_range_obstruction_of_finite_cut_bound {K : ℕ} (hK : 2 ≤ K) (hK' : K ≤ 76)
    (k : Site K) (hk : k.val % 2 = 0)
    (certificate : ∀ t : ℝ, 568 / 128 ≤ t → t ≤ 805 / 128 → 1 / 50 ≤ cutVacancyAt k t)
    (compare : ∀ {L} (h76 : 76 ≤ L) (r : ℕ) (terms : Interaction L), IsAdmissible r terms →
      ∀ t : ℝ, 568 / 128 ≤ t → t ≤ 805 / 128 → interactionNorm terms ≤ pxpNormFloor r →
      let P := siteVacancy (⟨k.val, k.isLt.trans_le (hK'.trans h76)⟩ : Site L)
      let Y := cutGenerator (centersIn L 1 (K - 2))
      let X := realtimeGenerator (fullPXP L + deformation terms)
      ‖matrixConjugation Y t P - matrixConjugation X t P‖ < 1 / 50)
    (r : ℕ) (minGap : ℝ) :
    ∃ (c : ℝ) (L₀ : ℕ), 0 < c ∧
      ∀ (L : ℕ), 2 ≤ L → L₀ ≤ L → Even L →
        ∀ (terms : Interaction L), IsAdmissible r terms →
          HasExactNeelTower (parent terms) minGap → c ≤ interactionNorm terms := by
  refine ⟨pxpNormFloor r, 76, pxpNormFloor_pos r, ?_⟩
  intro L hL h76 he terms ha htower
  by_contra! hsmall
  obtain ⟨base, gap, states, hg, _, energies, hspan, _⟩ := htower
  let t := 2 * Real.pi / gap
  obtain ⟨htlo, hthi⟩ := small_perturbation_revival_time_window hL he r terms ha base gap hg
    states energies hspan hsmall.le
  have hd := compare h76 r terms ha t htlo hthi hsmall.le
  let j : Site L := ⟨k.val, k.isLt.trans_le (hK'.trans h76)⟩
  have hj : j.val % 2 = 0 := hk
  have hzero := full_parent_vacancy_zero_at_revival hL he r terms ha j hj base gap hg
    states (fun k => (energies k).2) hspan
  let q := evenSpinEmbed L (fun _ => true)
  let A := matrixConjugation (cutGenerator (centersIn L 1 (K - 2))) t (siteVacancy j)
  let B := matrixConjugation (realtimeGenerator (fullPXP L + deformation terms)) t (siteVacancy j)
  have hentry := matrix_entry_norm_le (A - B) q q
  change B q q = 0 at hzero
  rw [Matrix.sub_apply, hzero, sub_zero] at hentry
  have hprob : (A q q).re = cutVacancyAt k t := by
    exact congrArg Complex.re (finite_cut_vacancy_independent_of_ring hK (hK'.trans h76) k t)
  have hcert := certificate t htlo hthi
  rw [← hprob] at hcert
  exact (not_lt_of_ge hcert) ((Complex.re_le_norm _).trans_lt (hentry.trans_lt hd))

theorem pxp_fixed_range_obstruction_of_cut_bound
    (certificate : ∀ t : ℝ, 568 / 128 ≤ t → t ≤ 805 / 128 → 1 / 50 ≤ cutVacancy t)
    (r : ℕ) (minGap : ℝ) :
    ∃ (c : ℝ) (L₀ : ℕ), 0 < c ∧
      ∀ (L : ℕ), 2 ≤ L → L₀ ≤ L → Even L →
        ∀ (terms : Interaction L), IsAdmissible r terms →
          HasExactNeelTower (parent terms) minGap → c ≤ interactionNorm terms := by
  refine pxp_fixed_range_obstruction_of_finite_cut_bound (by decide) (by decide)
    (36 : Site 73) (by decide) certificate ?_ r minGap
  intro L h76 r terms ha t htlo hthi hsmall
  have hp : 0 ≤ t := by linarith only [htlo]
  refine (cut_parent_conjugation_diff_bound h76 r terms ha t hp).trans_lt ?_
  have hBare : 2 * (2 * t) ^ 37 / (37 ! : ℕ) < 1 / 100 := by
    refine lt_of_le_of_lt ?_ PXPRevival.cut_boundary_error
    gcongr
  have heps : interactionNorm terms ≤ 1 / 100000 := hsmall.trans (min_le_left _ _)
  have hdef : 2 * t * 73 * interactionNorm terms < 1 / 100 := calc
    _ ≤ 2 * t * 73 * (1 / 100000) := by gcongr
    _ ≤ 2 * (805 / 128) * 73 * (1 / 100000) := by gcongr
    _ < _ := by norm_num
  linarith only [hBare, hdef]

end PXP

/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0, as described in qatlib-reference/LICENSE.
Authors: Qatlib Contributors

Adapted from Qatlib, Concepts/TrotterFormula/LieStrang/CommutatorProductFormula.lean.
Upstream commit 93adf0b6c772cbd59b1197a7b3b9135548edb82f, Apache-2.0.
Changes include selecting the Strang lemmas and providing the norm helper locally.
-/

open Matrix Set
open scoped Classical Matrix.Norms.L2Operator

namespace PXPRevival.Strang

private abbrev Operator (D : Type*) := Matrix D D ℂ

variable {D : Type*} [Fintype D] [DecidableEq D]

private theorem l2_norm_sandwich_le (A B C : Operator D)
    (ha : ‖A‖ ≤ 1) (hc : ‖C‖ ≤ 1) : ‖A * B * C‖ ≤ ‖B‖ := calc
  _ ≤ ‖A * B‖ * ‖C‖ := norm_mul_le _ _
  _ ≤ ‖A * B‖ := mul_le_of_le_one_right (norm_nonneg _) hc
  _ ≤ ‖A‖ * ‖B‖ := norm_mul_le _ _
  _ ≤ ‖B‖ := mul_le_of_le_one_left (norm_nonneg _) ha

private noncomputable def HamiltonianEvolution (H : Operator D) (t : ℝ) :
    Operator D := NormedSpace.exp ((-Complex.I * (t : ℂ)) • H)

private theorem hamiltonianEvolution_unitary {H : Operator D}
    (hH : H.IsHermitian) (t : ℝ) : HamiltonianEvolution H t ∈ unitary (Operator D) := by
  have hm : star H = H := hH
  let X : Operator D := (-Complex.I * (t : ℂ)) • H
  have hx : star X = -X := by
    dsimp [X]
    rw [star_smul, hm]
    simp
  change NormedSpace.exp X ∈ unitary (Operator D)
  rw [Unitary.mem_iff, NormedSpace.star_exp, hx, ←
    Matrix.exp_add_of_commute _ _ (Commute.refl X).neg_left, ←
    Matrix.exp_add_of_commute _ _ (Commute.refl X).neg_right]
  simp

private theorem l2_norm_unitary_le_one [Nonempty D] {U : Operator D}
    (hU : U ∈ unitary (Operator D)) : ‖U‖ ≤ 1 :=
  (CStarRing.norm_of_mem_unitary hU).le

noncomputable def pfComm {I : Type*} [Fintype I] (A B : Matrix I I ℂ) : Matrix I I ℂ := A*B-B*A

/-- The symmetric Strang step with half-time `A` evolutions surrounding a full-time `B`
evolution. -/
noncomputable def pfStrang (A B : Operator D) (t : ℝ) : Operator D :=
  HamiltonianEvolution A (t/2) * HamiltonianEvolution B t * HamiltonianEvolution A (t/2)

/-- The real-parameter matrix exponential `exp (s • X)`. -/
noncomputable def pfExp (X : Operator D) (s : ℝ) : Operator D :=
  NormedSpace.exp (s • X)

/-- The exponential path for `(-i t) • H` at parameter `s` equals Hamiltonian evolution under
`H` at time `s * t`. -/
private theorem pfExp_line (H : Operator D) (t s : ℝ) :
    pfExp ((-Complex.I * (t : ℂ)) • H) s = HamiltonianEvolution H (s * t) := by
  unfold pfExp HamiltonianEvolution
  congr 1
  ext i j
  simp [Matrix.smul_apply, Complex.real_smul]
  ring

/-- The exponential path `pfExp X` has derivative `pfExp X s * X` at `s`. -/
private theorem pfExp_deriv (X : Operator D) (s : ℝ) :
    HasDerivAt (pfExp X) (pfExp X s * X) s := hasDerivAt_exp_smul_const X s

/-- The reversed exponential path has derivative `-(X * pfExp X (-s))` at `s`. -/
private theorem pfExp_neg_deriv (X : Operator D) (s : ℝ) :
    HasDerivAt (fun u => pfExp X (-u)) (-(X * pfExp X (-s))) s := by
  convert! (hasDerivAt_exp_smul_const' (𝕂 := ℝ) X (-s)).scomp s (hasDerivAt_id s).neg using 1
  simp [pfExp]

/-- The derivative of exponential conjugation of `Y` is the exponential conjugation of `pfComm X
Y`. -/
private theorem pfConjugate_deriv (X Y : Operator D) (s : ℝ) :
    HasDerivAt (fun u => pfExp X u * Y * pfExp X (-u))
      (pfExp X s * pfComm X Y * pfExp X (-s)) s := by
  convert! ((pfExp_deriv X s).mul_const Y).mul (pfExp_neg_deriv X s) using 1
  simp only [pfComm]
  noncomm_ring

/-- If the exponential path is contractive for all real parameters, its conjugation has
first-order and second-order remainder bounds controlled by the first and second commutators
on `[0, 1]`. -/
private theorem pf_conjugate_bounds (X Y : Operator D)
    (hX : ∀ s : ℝ, ‖pfExp X s‖ ≤ 1) :
    ∀ s ∈ Icc (0 : ℝ) 1,
      ‖pfExp X s * Y * pfExp X (-s) - Y‖ ≤ s * ‖pfComm X Y‖ ∧
      ‖pfExp X s * Y * pfExp X (-s) - Y - s • pfComm X Y‖ ≤
        s ^ 2 / 2 * ‖pfComm X (pfComm X Y)‖ := by
  have hlin (Z : Operator D) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ‖pfExp X s * Z * pfExp X (-s) - Z‖ ≤ s * ‖pfComm X Z‖ := by
    have h := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun u (_ : u ∈ Icc (0 : ℝ) 1) => (pfConjugate_deriv X Z u).hasDerivWithinAt)
      (fun u (_ : u ∈ Ico (0 : ℝ) 1) => l2_norm_sandwich_le _ _ _ (hX u) (hX (-u))) s hs
    simpa [pfExp, mul_comm] using! h
  have hder (s : ℝ) : HasDerivAt
      (fun u => pfExp X u * Y * pfExp X (-u) - Y - u • pfComm X Y)
      (pfExp X s * pfComm X Y * pfExp X (-s) - pfComm X Y) s := by
    simpa only [id_eq, one_smul] using!
      ((pfConjugate_deriv X Y s).sub_const Y).sub ((hasDerivAt_id s).smul_const (pfComm X Y))
  intro s hs
  refine ⟨hlin Y s hs, ?_⟩
  have hbound : ∀ s ∈ Icc (0 : ℝ) 1,
      ‖pfExp X s * Y * pfExp X (-s) - Y - s • pfComm X Y‖ ≤
        s ^ 2 / 2 * ‖pfComm X (pfComm X Y)‖ := by
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (f := fun u => pfExp X u * Y * pfExp X (-u) - Y - u • pfComm X Y)
      (f' := fun u => pfExp X u * pfComm X Y * pfExp X (-u) - pfComm X Y)
      (B := fun u => u ^ 2 / 2 * ‖pfComm X (pfComm X Y)‖)
      (B' := fun u => u * ‖pfComm X (pfComm X Y)‖)
      (fun u _ => (hder u).continuousAt.continuousWithinAt)
      (fun u _ => (hder u).hasDerivWithinAt) (by simp [pfExp]) ?_ ?_
    · intro u
      convert! ((hasDerivAt_id u).pow 2).mul_const (‖pfComm X (pfComm X Y)‖ / 2) using 1
      · ext x; dsimp; ring
      · (try dsimp); ring
    · intro u hu
      exact hlin (pfComm X Y) u ⟨hu.1, hu.2.le⟩
  exact hbound s hs

private theorem pfExp_left_deriv (X : Operator D) (s : ℝ) :
    HasDerivAt (pfExp X) (X * pfExp X s) s := hasDerivAt_exp_smul_const' X s

/-- The path `pfExp X (1 - s)` has derivative `-(pfExp X (1 - s) * X)`. -/
private theorem pfExp_back_deriv (X : Operator D) (s : ℝ) :
    HasDerivAt (fun u => pfExp X (1-u)) (-(pfExp X (1-s) * X)) s := by
  have hi : HasDerivAt (fun u : ℝ => 1-u) (-1) s := by
    simpa using! (hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)
  convert! (pfExp_deriv X (1-s)).scomp s hi using 1
  simp

/-- The exponential at parameter `-s` is a left inverse of the exponential at parameter `s`. -/
private theorem pfExp_inverse (X : Operator D) (s : ℝ) :
    pfExp X (-s) * pfExp X s = 1 := by
  dsimp [pfExp]
  rw [neg_smul]
  rw [← Matrix.exp_add_of_commute _ _ ((Commute.refl (s • X)).neg_left),
    neg_add_cancel, NormedSpace.exp_zero]

theorem pf_strang_generators (T Y : Operator D)
    (hT : ∀ s : ℝ, ‖pfExp T s‖ ≤ 1) (hY : ∀ s : ℝ, ‖pfExp Y s‖ ≤ 1)
    (hZ : ∀ s : ℝ, ‖pfExp (T+T+Y) s‖ ≤ 1) :
    ‖pfExp T 1 * pfExp Y 1 * pfExp T 1 - pfExp (T+T+Y) 1‖ ≤
      (‖pfComm (-T) (pfComm (-T) Y)‖ + ‖pfComm Y (pfComm Y T)‖) / 6 := by
  let C := ‖pfComm (-T) (pfComm (-T) Y)‖ + ‖pfComm Y (pfComm Y T)‖
  let R : ℝ → Operator D := fun s =>
    Y - pfExp T (-s) * Y * pfExp T s + pfExp Y s * T * pfExp Y (-s) - T
  let f : ℝ → Operator D := fun s =>
    pfExp (T+T+Y) (1-s) * (pfExp T s * pfExp Y s * pfExp T s)
  let d : ℝ → Operator D := fun s =>
    pfExp (T+T+Y) (1-s) * (pfExp T s * R s * pfExp Y s * pfExp T s)
  have he (s : ℝ) : pfExp (-T) s = pfExp T (-s) := by simp [pfExp, smul_neg, neg_smul]
  have hback (s : ℝ) : pfExp T s * pfExp T (-s) = 1 := by
    simpa only [neg_neg] using! pfExp_inverse T (-s)
  have hcomm (s : ℝ) : T * pfExp T s = pfExp T s * T :=
    ((Commute.refl T).smul_right s).exp_right.eq
  have hcancel (s : ℝ) (V : Operator D) : pfExp T s * (pfExp T (-s) * V) = V := by
    rw [← mul_assoc, hback, one_mul]
  have hmove (s : ℝ) (V : Operator D) : pfExp T s * (T * V) = T * (pfExp T s * V) := by
    rw [← mul_assoc, ← hcomm, mul_assoc]
  have hd (s : ℝ) : HasDerivAt f (d s) s := by
    convert! (pfExp_back_deriv (T+T+Y) s).mul
      (((pfExp_left_deriv T s).mul (pfExp_left_deriv Y s)).mul (pfExp_left_deriv T s)) using 1
    dsimp [f, d, R]
    simp only [mul_sub, mul_add, sub_mul, add_mul]
    simp only [mul_assoc, pfExp_inverse, mul_one, hcancel, hmove]
    noncomm_ring
  have hR (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : ‖R s‖ ≤ s^2 / 2 * C := by
    have hneg : ∀ s : ℝ, ‖pfExp (-T) s‖ ≤ 1 := by intro u; rw [he]; exact hT _
    have h1 := (pf_conjugate_bounds (-T) Y hneg s hs).2
    have h2 := (pf_conjugate_bounds Y T hY s hs).2
    have hc : pfComm (-T) Y = pfComm Y T := by dsimp [pfComm]; noncomm_ring
    have hr : R s =
        -(pfExp (-T) s * Y * pfExp (-T) (-s) - Y - s • pfComm (-T) Y) +
          (pfExp Y s * T * pfExp Y (-s) - T - s • pfComm Y T) := by
      rw [he, he, neg_neg, hc]
      dsimp [R]
      abel
    rw [hr]
    calc
      _ ≤ ‖pfExp (-T) s * Y * pfExp (-T) (-s) - Y - s • pfComm (-T) Y‖ +
          ‖pfExp Y s * T * pfExp Y (-s) - T - s • pfComm Y T‖ := by
        simpa only [norm_neg] using! norm_add_le
          (-(pfExp (-T) s * Y * pfExp (-T) (-s) - Y - s • pfComm (-T) Y))
          (pfExp Y s * T * pfExp Y (-s) - T - s • pfComm Y T)
      _ ≤ _ := (add_le_add h1 h2).trans_eq (by dsimp [C]; ring)
  have hdn (s : ℝ) (hs : s ∈ Ico (0 : ℝ) 1) : ‖d s‖ ≤ s^2 * C / 2 := by
    dsimp [d]
    calc
      _ ≤ ‖pfExp T s * R s * pfExp Y s * pfExp T s‖ := by
        exact (norm_mul_le _ _).trans
            ((mul_le_mul_of_nonneg_right (hZ _) (norm_nonneg _)).trans_eq (one_mul _))
      _ ≤ ‖pfExp T s * R s * pfExp Y s‖ :=
        (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left (hT _) (norm_nonneg _)).trans_eq (mul_one _))
      _ ≤ ‖R s‖ := l2_norm_sandwich_le _ _ _ (hT _) (hY _)
      _ ≤ _ := (hR s ⟨hs.1, hs.2.le⟩).trans_eq (by ring)
  have hbound : ∀ s ∈ Icc (0 : ℝ) 1, ‖f s - f 0‖ ≤ s^3 * C / 6 := by
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (f := fun s => f s - f 0) (f' := d)
      (B := fun s => s^3 * C / 6) (B' := fun s => s^2 * C / 2)
      (fun s _ => ((hd s).sub_const _).continuousAt.continuousWithinAt)
      (fun s _ => ((hd s).sub_const _).hasDerivWithinAt) (by simp) ?_ hdn
    intro s
    convert! ((hasDerivAt_id s).pow 3).mul_const (C / 6) using 1
    · ext u; dsimp; ring
    · (try dsimp); ring
  simpa [f, pfExp, C] using! hbound 1 ⟨zero_le_one, le_rfl⟩

omit [DecidableEq D] in
private theorem pfComm_scaled (A B : Operator D) (a b : ℂ) :
    pfComm (a • A) (b • B) = (a*b) • pfComm A B := by
  simp only [pfComm, Matrix.smul_mul, Matrix.mul_smul, smul_sub, smul_smul]
  rw [mul_comm b a]

theorem product_formula_strang_nested_commutator [Nonempty D] (A B : Operator D) (t : ℝ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ‖pfStrang A B t - HamiltonianEvolution (A+B) t‖ ≤
      |t|^3 / 12 * ‖pfComm B (pfComm B A)‖ + |t|^3 / 24 * ‖pfComm A (pfComm A B)‖ := by
  let c : ℂ := -Complex.I * (t : ℂ)
  let a : ℂ := c / 2
  let T : Operator D := a • A
  let Y : Operator D := c • B
  have hn (H : Operator D) (hH : H.IsHermitian) (u s : ℝ) :
      ‖pfExp ((-Complex.I * (u : ℂ)) • H) s‖ ≤ 1 := by
    rw [pfExp_line]
    exact l2_norm_unitary_le_one (hamiltonianEvolution_unitary hH _)
  have ha : a = -Complex.I * ((t/2 : ℝ) : ℂ) := by dsimp [a, c]; push_cast; ring
  have hc2 : a+a = c := by dsimp [a]; ring
  have hz : T+T+Y = c • (A+B) := by
    simp only [T, Y, ← add_smul, hc2, smul_add]
  have h := pf_strang_generators T Y (by rw [show T = (-Complex.I * ((t/2 : ℝ) : ℂ)) • A from by rw [← ha]]; exact hn A hA _)
    (hn B hB t) (by rw [hz]; exact hn _ (hA.add hB) t)
  have hcn : ‖c‖ = |t| := by simp [c, Complex.norm_real, Real.norm_eq_abs]
  have han : ‖a‖ = |t| / 2 := by rw [show a = c / 2 from rfl, norm_div, hcn]; norm_num
  have hn1 : ‖pfComm (-T) (pfComm (-T) Y)‖ = |t|^3 / 4 * ‖pfComm A (pfComm A B)‖ := by
    rw [show -T = (-a) • A from (neg_smul a A).symm]
    change ‖pfComm ((-a) • A) (pfComm ((-a) • A) (c • B))‖ = _
    rw [pfComm_scaled, pfComm_scaled, norm_smul, norm_mul, norm_mul]
    simp only [norm_neg, han, hcn]
    ring
  have hn2 : ‖pfComm Y (pfComm Y T)‖ = |t|^3 / 2 * ‖pfComm B (pfComm B A)‖ := by
    rw [pfComm_scaled, pfComm_scaled, norm_smul]
    simp only [norm_mul, hcn, han]
    ring
  have ht1 : pfExp T 1 = HamiltonianEvolution A (t/2) := by
    change pfExp (a • A) 1 = _
    rw [ha, pfExp_line, one_mul]
  have hy1 : pfExp Y 1 = HamiltonianEvolution B t := by
    change pfExp ((-Complex.I * (t : ℂ)) • B) 1 = _
    rw [pfExp_line, one_mul]
  have hz1 : pfExp (T+T+Y) 1 = HamiltonianEvolution (A+B) t := by
    rw [hz]
    change pfExp ((-Complex.I * (t : ℂ)) • (A+B)) 1 = _
    rw [pfExp_line, one_mul]
  rw [hn1, hn2, ht1, hy1, hz1] at h
  exact h.trans_eq (by ring)

end PXPRevival.Strang


open Matrix
open scoped Classical Matrix.Norms.L2Operator

noncomputable section
namespace PXP

variable {L : ℕ}

def cutParityCenters (L : ℕ) (p : Fin 2) : Finset (Site L) :=
  (centersIn L 1 (L - 2)).filter fun j => j.val % 2 = p.val

def cutLayer (L : ℕ) (p : Fin 2) : FullMatrix L :=
  ∑ j ∈ cutParityCenters L p, fullFlipTerm j

private theorem mem_cutParityCenters {p : Fin 2} {i : Site L} :
    i ∈ cutParityCenters L p ↔ (1 ≤ i.val ∧ i.val ≤ (L - 2)) ∧ i.val % 2 = p.val := by
  simp only [cutParityCenters, Finset.mem_filter, mem_centersIn]

private def cutAdjacent (i j : Site L) : Prop := i.val + 1 = j.val ∨ j.val + 1 = i.val

private instance (i j : Site L) : Decidable (cutAdjacent i j) := by
  unfold cutAdjacent
  infer_instance

private theorem cutFlip_commute_same_parity (p : Fin 2) {i j : Site L}
    (hi : i ∈ cutParityCenters L p) (hj : j ∈ cutParityCenters L p) :
    Commute (fullFlipTerm i) (fullFlipTerm j) := by
  obtain ⟨_, hip⟩ := mem_cutParityCenters.mp hi
  obtain ⟨hj', hjp⟩ := mem_cutParityCenters.mp hj
  by_cases h : i = j
  · subst j
    exact Commute.refl _
  · have hne : i.val ≠ j.val := fun e => h (Fin.ext e)
    exact cut_interior_flip_terms_commute_of_separation hj'.1 (by omega) (by omega)

private theorem cutFlip_commute_between_parities {p q : Fin 2} (hpq : p ≠ q)
    {i j : Site L} (hi : i ∈ cutParityCenters L p) (hj : j ∈ cutParityCenters L q)
    (hd : ¬ cutAdjacent i j) :
    Commute (fullFlipTerm i) (fullFlipTerm j) := by
  obtain ⟨_, hip⟩ := mem_cutParityCenters.mp hi
  obtain ⟨hj', hjq⟩ := mem_cutParityCenters.mp hj
  have hpq' : p.val ≠ q.val := fun e => hpq (Fin.ext e)
  exact cut_interior_flip_terms_commute_of_separation hj'.1 (by omega)
    (by unfold cutAdjacent at hd; omega)

private theorem card_adjacent_cut_centers (p : Fin 2) (j : Site L)
    (hj : j ∈ centersIn L 1 (L - 2)) :
    ((cutParityCenters L p).filter (fun i => cutAdjacent i j)).card ≤ 2 := by
  refine (Finset.card_le_card (t := {previous j, next j}) ?_).trans Finset.card_le_two
  intro i hi
  have ha := (Finset.mem_filter.mp hi).2
  obtain ⟨hlo, hhi⟩ := mem_centersIn.mp hj
  rw [Finset.mem_insert, Finset.mem_singleton]
  rcases ha with ha | ha
  · left
    apply Fin.ext
    rw [previous_value, ite_eq_right (by omega)]
    omega
  · right
    apply Fin.ext
    rw [next_value, ite_eq_right (by omega)]
    exact ha.symm

private theorem cut_term_norm_le (hL : 3 ≤ L) (i : Site L) : ‖fullFlipTerm i‖ ≤ 1 :=
  fullFlipTerm_norm_le (by omega) i

private theorem cut_double_site_comm_norm_le (hL : 3 ≤ L) (k i j : Site L) :
    ‖operatorCommutator (fullFlipTerm k) (operatorCommutator (fullFlipTerm i) (fullFlipTerm j))‖ ≤ 4 := by
  have hinner : ‖operatorCommutator (fullFlipTerm i) (fullFlipTerm j)‖ ≤ 2 := by
    refine (operatorCommutator_norm_le _ _).trans ?_
    calc
      _ ≤ ((2 : ℝ) * 1) * 1 := by gcongr <;> exact cut_term_norm_le hL _
      _ = _ := by norm_num
  refine (operatorCommutator_norm_le _ _).trans ?_
  calc
    _ ≤ ((2 : ℝ) * 1) * 2 := by
      gcongr
      exact cut_term_norm_le hL k
    _ = _ := by norm_num

private theorem cut_double_comm_one_pair_norm_le (hL : 3 ≤ L) {p q : Fin 2} (hpq : p ≠ q)
    {i j : Site L} (hi : i ∈ cutParityCenters L p) (hj : j ∈ cutParityCenters L q) :
    ‖operatorCommutator (cutLayer L p) (operatorCommutator (fullFlipTerm i) (fullFlipTerm j))‖ ≤ 8 := by
  let C (k : Site L) := operatorCommutator (fullFlipTerm k)
    (operatorCommutator (fullFlipTerm i) (fullFlipTerm j))
  let N := (cutParityCenters L p).filter (fun k => cutAdjacent k j)
  have hsum : (∑ k ∈ cutParityCenters L p, C k) = ∑ k ∈ N, C k := by
    unfold N
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k hk
    by_cases ha : cutAdjacent k j
    · rw [ite_eq_left ha]
    · rw [ite_eq_right ha]
      have hki := cutFlip_commute_same_parity p hk hi
      have hkj := cutFlip_commute_between_parities hpq hk hj ha
      exact sub_eq_zero.mpr ((hki.mul_right hkj).sub_right (hkj.mul_right hki)).eq
  have hn : (N.card : ℝ) ≤ 2 := by
    exact_mod_cast card_adjacent_cut_centers p j (mem_centersIn.mpr (mem_cutParityCenters.mp hj).1)
  rw [cutLayer, operatorCommutator_sum_left, hsum]
  calc
    _ ≤ ∑ k ∈ N, ‖C k‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ N, (4 : ℝ) := Finset.sum_le_sum fun k _ => cut_double_site_comm_norm_le hL k i j
    _ = (N.card : ℝ) * 4 := by simp
    _ ≤ _ := by linarith only [hn]

private def adjacentCutPairs (L : ℕ) (p q : Fin 2) : Finset (Site L × Site L) :=
  ((cutParityCenters L p).product (cutParityCenters L q)).filter (fun ij => cutAdjacent ij.1 ij.2)

private theorem card_adjacent_cut_pairs (p q : Fin 2) (hpq : p ≠ q) :
    (adjacentCutPairs L p q).card ≤ (L - 3) := by
  let f (ij : Site L × Site L) : ℕ := min ij.1.val ij.2.val
  have hdata (ij : Site L × Site L) (hij : ij ∈ adjacentCutPairs L p q) :
      ((1 ≤ ij.1.val ∧ ij.1.val ≤ (L - 2)) ∧ ij.1.val % 2 = p.val) ∧
      ((1 ≤ ij.2.val ∧ ij.2.val ≤ (L - 2)) ∧ ij.2.val % 2 = q.val) ∧
      (ij.1.val + 1 = ij.2.val ∨ ij.2.val + 1 = ij.1.val) := by
    obtain ⟨hm, ha⟩ := Finset.mem_filter.mp hij
    obtain ⟨hi, hj⟩ := Finset.mem_product.mp hm
    exact ⟨mem_cutParityCenters.mp hi, mem_cutParityCenters.mp hj, ha⟩
  refine (Finset.card_le_card_of_injOn (t := Finset.Icc 1 (L - 3)) f ?_ ?_).trans ?_
  · intro ij hij
    have hd := hdata ij hij
    change f ij ∈ Finset.Icc 1 (L - 3)
    rw [Finset.mem_Icc]
    dsimp [f]
    omega
  · intro ij hij kl hkl heq
    have hd₁ := hdata ij hij
    have hd₂ := hdata kl hkl
    have hpq' : p.val ≠ q.val := fun h => hpq (Fin.ext h)
    dsimp [f] at heq
    apply Prod.ext <;> apply Fin.ext <;> omega
  · simp [Nat.card_Icc]

theorem cutLayer_nested_commutator_norm_le (hL : 3 ≤ L) (p q : Fin 2) (hpq : p ≠ q) :
    ‖operatorCommutator (cutLayer L p) (operatorCommutator (cutLayer L p) (cutLayer L q))‖ ≤ ((L - 3 : ℕ) : ℝ) * 8 := by
  let W := (cutParityCenters L p).product (cutParityCenters L q)
  let C (ij : Site L × Site L) := operatorCommutator (cutLayer L p)
    (operatorCommutator (fullFlipTerm ij.1) (fullFlipTerm ij.2))
  have he : operatorCommutator (cutLayer L p) (cutLayer L q) =
      ∑ i ∈ cutParityCenters L p, ∑ j ∈ cutParityCenters L q,
        operatorCommutator (fullFlipTerm i) (fullFlipTerm j) := by
    rw [cutLayer, cutLayer, operatorCommutator_sum_left]
    simp only [operatorCommutator_sum_right]
  have heq : operatorCommutator (cutLayer L p) (operatorCommutator (cutLayer L p) (cutLayer L q)) =
      ∑ ij ∈ W, C ij := by
    simp only [he, operatorCommutator_sum_right]
    exact (Finset.sum_product (cutParityCenters L p) (cutParityCenters L q) C).symm
  have htrim : (∑ ij ∈ W, C ij) = ∑ ij ∈ adjacentCutPairs L p q, C ij := by
    unfold adjacentCutPairs
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro ij hij
    obtain ⟨hi, hj⟩ := Finset.mem_product.mp hij
    by_cases ha : cutAdjacent ij.1 ij.2
    · rw [ite_eq_left ha]
    · rw [ite_eq_right ha]
      have hz := (cutFlip_commute_between_parities hpq hi hj ha).eq
      simp only [C, operatorCommutator, hz, sub_self, mul_zero, zero_mul]
  rw [heq, htrim]
  calc
    _ ≤ ∑ ij ∈ adjacentCutPairs L p q, ‖C ij‖ := norm_sum_le _ _
    _ ≤ ∑ _ij ∈ adjacentCutPairs L p q, (8 : ℝ) := by
      apply Finset.sum_le_sum
      intro ij hij
      obtain ⟨hi, hj⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hij).1
      exact cut_double_comm_one_pair_norm_le hL hpq hi hj
    _ = ((adjacentCutPairs L p q).card : ℝ) * 8 := by simp
    _ ≤ _ := by
      have h := card_adjacent_cut_pairs (L := L) p q hpq
      exact_mod_cast Nat.mul_le_mul_right 8 h

theorem cutLayer_isHermitian (hL : 3 ≤ L) (p : Fin 2) : (cutLayer L p).IsHermitian := by
  change star (∑ j ∈ cutParityCenters L p, fullFlipTerm j) = ∑ j ∈ cutParityCenters L p, fullFlipTerm j
  rw [star_sum]
  exact Finset.sum_congr rfl fun j _ => (fullFlipTerm_isHermitian (by omega) j).eq

private theorem cutLayer_sum :
    cutLayer L 0 + cutLayer L 1 = ∑ j ∈ centersIn L 1 (L - 2), fullFlipTerm j := by
  have hodd (j : Site L) : j.val % 2 = 1 ↔ ¬ j.val % 2 = 0 := by omega
  change (∑ j ∈ (centersIn L 1 (L - 2)).filter (fun j => j.val % 2 = 0), fullFlipTerm j) +
    (∑ j ∈ (centersIn L 1 (L - 2)).filter (fun j => j.val % 2 = 1), fullFlipTerm j) = _
  simp only [hodd, Finset.sum_filter_add_sum_filter_not]

def cutStrangStep (L : ℕ) (t : ℝ) : FullMatrix L :=
  matrixFlow (realtimeGenerator (cutLayer L 0)) (t / 2) *
    matrixFlow (realtimeGenerator (cutLayer L 1)) t *
    matrixFlow (realtimeGenerator (cutLayer L 0)) (t / 2)

private theorem strang_power_fuse {M : Type*} [Monoid M] (A B : M) (n : ℕ) :
    (A * B * A) ^ (n + 1) = A * (B * (A * A)) ^ n * B * A := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ (A * B * A) (n + 1), ih, pow_succ (B * (A * A)) n]
    simp only [mul_assoc]

theorem cut_strang_power_fused (L : ℕ) (t : ℝ) (n : ℕ) :
    let A := matrixFlow (realtimeGenerator (cutLayer L 0)) (t / 2)
    let B := matrixFlow (realtimeGenerator (cutLayer L 1)) t
    let C := matrixFlow (realtimeGenerator (cutLayer L 0)) t
    cutStrangStep L t ^ (n + 1) = A * (B * C) ^ n * B * A := by
  let X := realtimeGenerator (cutLayer L 0)
  let A := matrixFlow X (t / 2)
  let B := matrixFlow (realtimeGenerator (cutLayer L 1)) t
  let C := matrixFlow X t
  have hhalf : A * A = C := by
    simp only [A, C, matrixFlow]
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul,
      show t / 2 + t / 2 = t by ring]
  change (A * B * A) ^ (n + 1) = A * (B * C) ^ n * B * A
  rw [strang_power_fuse, hhalf]

private theorem cutLayer_generator_sum :
    realtimeGenerator (cutLayer L 0 + cutLayer L 1) = cutGenerator (centersIn L 1 (L - 2)) := by
  rw [cutLayer_sum]
  simp only [realtimeGenerator, cutGenerator, Finset.smul_sum]

private theorem pfEvolution_eq_cutFlow (A : FullMatrix L) (t : ℝ) :
    PXPRevival.Strang.HamiltonianEvolution A t = matrixFlow (realtimeGenerator A) t := by
  change NormedSpace.exp ((-Complex.I * (t : ℂ)) • A) =
    NormedSpace.exp ((t : ℂ) • ((-Complex.I) • A))
  rw [smul_smul, mul_comm (t : ℂ)]

theorem cut_strang_step_error_at (hL : 3 ≤ L) (t : ℝ) (ht : 0 ≤ t) :
    ‖cutStrangStep L t - matrixFlow (cutGenerator (centersIn L 1 (L - 2))) t‖ ≤ ((L - 3 : ℕ) : ℝ) * t ^ 3 := by
  have h := PXPRevival.Strang.product_formula_strang_nested_commutator
    (cutLayer L 0) (cutLayer L 1) t (cutLayer_isHermitian hL 0) (cutLayer_isHermitian hL 1)
  simp only [PXPRevival.Strang.pfStrang, pfEvolution_eq_cutFlow, cutLayer_generator_sum,
    abs_of_nonneg ht] at h
  change ‖cutStrangStep L t - matrixFlow (cutGenerator (centersIn L 1 (L - 2))) t‖ ≤
    t ^ 3 / 12 * ‖operatorCommutator (cutLayer L 1) (operatorCommutator (cutLayer L 1) (cutLayer L 0))‖ +
      t ^ 3 / 24 * ‖operatorCommutator (cutLayer L 0) (operatorCommutator (cutLayer L 0) (cutLayer L 1))‖ at h
  refine h.trans ?_
  calc
    _ ≤ t ^ 3 / 12 * (((L - 3 : ℕ) : ℝ) * 8) + t ^ 3 / 24 * (((L - 3 : ℕ) : ℝ) * 8) :=
      add_le_add (mul_le_mul_of_nonneg_left (cutLayer_nested_commutator_norm_le hL 1 0 (by decide)) (by positivity))
        (mul_le_mul_of_nonneg_left (cutLayer_nested_commutator_norm_le hL 0 1 (by decide)) (by positivity))
    _ = _ := by ring

private theorem cutStrangStep_norm_le (hL : 3 ≤ L) (t : ℝ) : ‖cutStrangStep L t‖ ≤ 1 := by
  have h (p : Fin 2) (u : ℝ) : ‖matrixFlow (realtimeGenerator (cutLayer L p)) u‖ ≤ 1 :=
    (CStarRing.norm_of_mem_unitary (matrixFlow_unitary_of_skew _
      (realtimeGenerator_skew (cutLayer_isHermitian hL p)) u)).le
  let A := matrixFlow (realtimeGenerator (cutLayer L 0)) (t / 2)
  let B := matrixFlow (realtimeGenerator (cutLayer L 1)) t
  change ‖A * B * A‖ ≤ 1
  calc
    _ ≤ (‖A‖ * ‖B‖) * ‖A‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ (1 * 1) * 1 := by gcongr <;> exact h _ _
    _ = _ := by norm_num

private theorem norm_pow_sub_le_of_contractive {R : Type*} [NormedRing R] [NormOneClass R]
    (S E : R) (hnS : ‖S‖ ≤ 1) (hnE : ‖E‖ ≤ 1) (n : ℕ) :
    ‖S ^ n - E ^ n‖ ≤ (n : ℝ) * ‖S - E‖ := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hpow : ‖E ^ k‖ ≤ 1 := (norm_pow_le E k).trans
      ((pow_le_pow_left₀ (norm_nonneg E) hnE k).trans_eq (one_pow k))
    have hsplit : S ^ (k + 1) - E ^ (k + 1) =
        (S ^ k - E ^ k) * S + E ^ k * (S - E) := by
      rw [pow_succ, pow_succ]
      noncomm_ring
    rw [hsplit]
    calc
      _ ≤ ‖(S ^ k - E ^ k) * S‖ + ‖E ^ k * (S - E)‖ := norm_add_le _ _
      _ ≤ ‖S ^ k - E ^ k‖ + ‖S - E‖ :=
        add_le_add ((norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hnS))
          ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hpow))
      _ ≤ (k : ℝ) * ‖S - E‖ + ‖S - E‖ := add_le_add ih le_rfl
      _ = _ := by push_cast; ring

theorem cut_strang_iterate_error_at (hL : 3 ≤ L) (t : ℝ) (ht : 0 ≤ t) (n : ℕ) :
    ‖cutStrangStep L t ^ n - matrixFlow (cutGenerator (centersIn L 1 (L - 2))) ((n : ℝ) * t)‖ ≤
      (n : ℝ) * ((L - 3 : ℕ) : ℝ) * t ^ 3 := by
  let X := cutGenerator (centersIn L 1 (L - 2))
  let E := matrixFlow X t
  let S := cutStrangStep L t
  have hExact : matrixFlow X ((n : ℝ) * t) = E ^ n := by
    change NormedSpace.exp (((n : ℝ) * t) • X) = _
    rw [mul_smul, Nat.cast_smul_eq_nsmul, Matrix.exp_nsmul]
    rfl
  rw [hExact]
  have hnS : ‖S‖ ≤ 1 := cutStrangStep_norm_le hL t
  have hnE : ‖E‖ ≤ 1 := (CStarRing.norm_of_mem_unitary
    (matrixFlow_unitary_of_skew X (cutGenerator_skew (by omega) _) t)).le
  calc
    ‖S ^ n - E ^ n‖ ≤ (n : ℝ) * ‖S - E‖ := norm_pow_sub_le_of_contractive S E hnS hnE n
    _ ≤ (n : ℝ) * (((L - 3 : ℕ) : ℝ) * t ^ 3) := mul_le_mul_of_nonneg_left (cut_strang_step_error_at hL t ht) (by positivity)
    _ = _ := by ring

theorem cut_strang_iterate_error (t : ℝ) (ht : 0 ≤ t) (n : ℕ) :
    ‖cutStrangStep 73 t ^ n - matrixFlow (cutGenerator (centersIn 73 1 71)) ((n : ℝ) * t)‖ ≤
      (n : ℝ) * 70 * t ^ 3 :=
  cut_strang_iterate_error_at (by decide : 3 ≤ 73) t ht n

end PXP


namespace PXPRevival

def rotationTime (half : Bool) : ℝ := if half then 1 / 256 else 1 / 128

def rotationCosInt (half : Bool) : ℤ := if half then 2147467264 else 2147418112

def rotationSinInt (half : Bool) : ℤ := if half then 8388587 else 16777045

private theorem cos_dyadic_error (t c : ℝ) (ht : 0 ≤ t) (h₁ : t ≤ 1)
    (hr : t ^ 4 * (5 / 96) + |1 - t ^ 2 / 2 - c| ≤ 1 / (dyadicScale : ℝ)) :
    ‖Complex.cos (t : ℂ) - (c : ℂ)‖ ≤ 1 / (dyadicScale : ℝ) := by
  have hn : ‖(t : ℂ)‖ = t := Complex.norm_of_nonneg ht
  have hc := Complex.cos_bound (show ‖(t : ℂ)‖ ≤ 1 by rw [hn]; exact h₁)
  rw [hn] at hc
  let z : ℂ := 1 - (t : ℂ) ^ 2 / 2
  have hcast : z - (c : ℂ) = ((1 - t ^ 2 / 2 - c : ℝ) : ℂ) := by
    dsimp [z]
    push_cast
    ring
  calc
    _ = ‖(Complex.cos (t : ℂ) - z) + (z - (c : ℂ))‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖Complex.cos (t : ℂ) - z‖ + ‖z - (c : ℂ)‖ := norm_add_le _ _
    _ ≤ _ := by
      rw [hcast, Complex.norm_real, Real.norm_eq_abs]
      exact (add_le_add hc (le_refl |1 - t ^ 2 / 2 - c|)).trans hr

private theorem sin_dyadic_error (t c : ℝ) (ht : 0 ≤ t) (h₁ : t ≤ 1)
    (hr : t ^ 5 / 100 + |t - t ^ 3 / 6 - c| ≤ 1 / (dyadicScale : ℝ)) :
    ‖Complex.sin (t : ℂ) - (c : ℂ)‖ ≤ 1 / (dyadicScale : ℝ) := by
  have hn : ‖(t : ℂ)‖ = t := Complex.norm_of_nonneg ht
  have hc := Complex.sin_bound (show ‖(t : ℂ)‖ ≤ 1 by rw [hn]; exact h₁)
  rw [hn] at hc
  let z : ℂ := (t : ℂ) - (t : ℂ) ^ 3 / 6
  have hcast : z - (c : ℂ) = ((t - t ^ 3 / 6 - c : ℝ) : ℂ) := by
    dsimp [z]
    push_cast
    ring
  calc
    _ = ‖(Complex.sin (t : ℂ) - z) + (z - (c : ℂ))‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖Complex.sin (t : ℂ) - z‖ + ‖z - (c : ℂ)‖ := norm_add_le _ _
    _ ≤ _ := by
      rw [hcast, Complex.norm_real, Real.norm_eq_abs]
      exact (add_le_add hc (le_refl |t - t ^ 3 / 6 - c|)).trans hr

theorem rotation_scalar_errors (half : Bool) :
    ‖Complex.cos (rotationTime half : ℂ) - ((rotationCosInt half : ℝ) / ↑dyadicScale : ℝ)‖
      ≤ 1 / (dyadicScale : ℝ) ∧
    ‖Complex.sin (rotationTime half : ℂ) - ((rotationSinInt half : ℝ) / ↑dyadicScale : ℝ)‖
      ≤ 1 / (dyadicScale : ℝ) := by
  cases half <;> constructor
  all_goals
    first | apply cos_dyadic_error | apply sin_dyadic_error
    all_goals norm_num [rotationTime, rotationCosInt, rotationSinInt, dyadicScale, abs_of_nonneg,
      abs_of_nonpos]

def coarseRotationTime (half : Bool) : ℝ := if half then 1 / 128 else 1 / 64

def coarseRotationCosInt (half : Bool) : ℤ := if half then rotationCosInt false else 2147221509

def coarseRotationSinInt (half : Bool) : ℤ := if half then rotationSinInt false else 33553067

private theorem cos_twice_dyadic_error (x s c : ℝ) (hx : 0 ≤ x) (hz : |s| ≤ x)
    (hs : ‖Complex.sin (x : ℂ) - (s : ℂ)‖ ≤ 1 / (dyadicScale : ℝ))
    (hr : 2 * (1 / (dyadicScale : ℝ)) * (2 * x) + |1 - 2 * s ^ 2 - c| ≤ 1 / (dyadicScale : ℝ)) :
    ‖Complex.cos ((2 * x : ℝ) : ℂ) - (c : ℂ)‖ ≤ 1 / (dyadicScale : ℝ) := by
  rw [← Complex.ofReal_sin, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hs
  have hu : |Real.sin x + s| ≤ 2 * x := by
    have h : |Real.sin x| ≤ |x| := Real.abs_sin_le_abs
    rw [abs_of_nonneg hx] at h
    exact (abs_add_le _ _).trans (by linarith only [h, hz])
  have ha : Real.cos (2 * x) = 1 - 2 * Real.sin x ^ 2 := by
    rw [Real.cos_two_mul]
    nlinarith only [Real.sin_sq_add_cos_sq x]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ha]
  calc
    _ ≤ |(1 - 2 * Real.sin x ^ 2) - (1 - 2 * s ^ 2)| + |1 - 2 * s ^ 2 - c| := abs_sub_le _ _ _
    _ = 2 * |Real.sin x - s| * |Real.sin x + s| + |1 - 2 * s ^ 2 - c| := by
      rw [show (1 - 2 * Real.sin x ^ 2) - (1 - 2 * s ^ 2) =
        (-2) * (Real.sin x - s) * (Real.sin x + s) by ring, abs_mul, abs_mul]
      norm_num
    _ ≤ 2 * (1 / (dyadicScale : ℝ)) * (2 * x) + |1 - 2 * s ^ 2 - c| := by
      gcongr
      norm_num [dyadicScale]
    _ ≤ _ := hr

private theorem coarse_rotation_cos_error :
    ‖Complex.cos ((1 / 64 : ℝ) : ℂ) - ((2147221509 / (dyadicScale : ℝ) : ℝ) : ℂ)‖ ≤
      1 / (dyadicScale : ℝ) := by
  rw [show (1 / 64 : ℝ) = 2 * (1 / 128) by norm_num]
  exact cos_twice_dyadic_error (1 / 128) ((rotationSinInt false : ℝ) / dyadicScale) _
    (by norm_num) (by norm_num [rotationSinInt, dyadicScale]) (rotation_scalar_errors false).2
    (by norm_num [rotationSinInt, dyadicScale])

theorem coarse_rotation_scalar_errors (half : Bool) :
    ‖Complex.cos (coarseRotationTime half : ℂ) - ((coarseRotationCosInt half : ℝ) / ↑dyadicScale : ℝ)‖
      ≤ 1 / (dyadicScale : ℝ) ∧
    ‖Complex.sin (coarseRotationTime half : ℂ) - ((coarseRotationSinInt half : ℝ) / ↑dyadicScale : ℝ)‖
      ≤ 1 / (dyadicScale : ℝ) := by
  cases half
  · refine ⟨coarse_rotation_cos_error, ?_⟩
    apply sin_dyadic_error
    all_goals norm_num [coarseRotationTime, coarseRotationSinInt, dyadicScale]
  · exact rotation_scalar_errors false

def shortRotationTime (half : Bool) : ℝ := if half then 1 / 96 else 1 / 48

def shortRotationCosInt (half : Bool) : ℤ := if half then 2147367141 else 2147017631

def shortRotationSinInt (half : Bool) : ℤ := if half then 22369217 else 44736006

theorem short_rotation_scalar_errors (half : Bool) :
    ‖Complex.cos (shortRotationTime half : ℂ) - ((shortRotationCosInt half : ℝ) / ↑dyadicScale : ℝ)‖
      ≤ 1 / (dyadicScale : ℝ) ∧
    ‖Complex.sin (shortRotationTime half : ℂ) - ((shortRotationSinInt half : ℝ) / ↑dyadicScale : ℝ)‖
      ≤ 1 / (dyadicScale : ℝ) := by
  have haux : ‖Complex.sin ((1 / 192 : ℝ) : ℂ) - ((11184760 / (dyadicScale : ℝ) : ℝ) : ℂ)‖ ≤
      1 / (dyadicScale : ℝ) := by
    apply sin_dyadic_error
    all_goals norm_num [dyadicScale]
  have hsin : ‖Complex.sin ((1 / 96 : ℝ) : ℂ) - ((22369217 / (dyadicScale : ℝ) : ℝ) : ℂ)‖ ≤
      1 / (dyadicScale : ℝ) := by
    apply sin_dyadic_error
    all_goals norm_num [dyadicScale]
  cases half
  · constructor
    · change ‖Complex.cos ((1 / 48 : ℝ) : ℂ) - ((2147017631 / (dyadicScale : ℝ) : ℝ) : ℂ)‖ ≤ _
      rw [show (1 / 48 : ℝ) = 2 * (1 / 96) by norm_num]
      exact cos_twice_dyadic_error _ _ _ (by norm_num) (by norm_num [dyadicScale]) hsin
        (by norm_num [dyadicScale])
    · apply sin_dyadic_error
      all_goals norm_num [shortRotationTime, shortRotationSinInt, dyadicScale]
  · refine ⟨?_, hsin⟩
    change ‖Complex.cos ((1 / 96 : ℝ) : ℂ) - ((2147367141 / (dyadicScale : ℝ) : ℝ) : ℂ)‖ ≤ _
    rw [show (1 / 96 : ℝ) = 2 * (1 / 192) by norm_num]
    exact cos_twice_dyadic_error _ _ _ (by norm_num) (by norm_num [dyadicScale]) haux
      (by norm_num [dyadicScale])

end PXPRevival


open Matrix
open scoped Classical Matrix.Norms.L2Operator

noncomputable section
namespace PXP

private theorem matrix_exp_mul_of_eigenmatrix {J : Type*} [Fintype J] [DecidableEq J]
    (A P : Matrix J J ℂ) (z : ℂ) (h : A * P = z • P) :
    NormedSpace.exp A * P = Complex.exp z • P := by
  have hpow (n : ℕ) : A ^ n * P = (z ^ n) • P := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_assoc, ih, Matrix.mul_smul, h, smul_smul, pow_succ]
  let f : Matrix J J ℂ →+ Matrix J J ℂ :=
    ⟨⟨fun B => B * P, zero_mul _⟩, fun _ _ => add_mul _ _ _⟩
  let g : ℂ →+ Matrix J J ℂ :=
    ⟨⟨fun w => w • P, zero_smul _ _⟩, fun _ _ => add_smul _ _ _⟩
  have hf := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) A).map f (continuous_id.mul_const P)
  have hg := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) z).map g
    (continuous_id.smul continuous_const)
  change HasSum (fun n : ℕ => ((↑n.factorial : ℂ)⁻¹ • A ^ n) * P)
    (NormedSpace.exp A * P) at hf
  change HasSum (fun n : ℕ => ((↑n.factorial : ℂ)⁻¹ • z ^ n) • P)
    (NormedSpace.exp z • P) at hg
  simp only [Matrix.smul_mul, hpow, smul_smul, smul_eq_mul] at hf hg
  rw [Complex.exp_eq_exp_ℂ]
  exact hf.unique hg

variable {L : ℕ}

theorem fullFlipTerm_flow_formula (hL : 2 ≤ L) (j : Site L) (t : ℝ) :
    matrixFlow (realtimeGenerator (fullFlipTerm j)) t =
      1 + (Complex.cos t - 1) • flippableDiagonal j +
        (-Complex.I * Complex.sin t) • fullFlipTerm j := by
  let H := fullFlipTerm j
  let D := flippableDiagonal j
  let P₀ := (1 : FullMatrix L) - D
  let Pplus := (1 / 2 : ℂ) • (D + H)
  let Pminus := (1 / 2 : ℂ) • (D - H)
  let z := -Complex.I * (t : ℂ)
  have hHd : H * D = H := fullFlipTerm_mul_flippableDiagonal j
  have hHH : H * H = D := fullFlipTerm_mul_self hL j
  have h₀ : (z • H) * P₀ = (0 : ℂ) • P₀ := by
    simp only [P₀, Matrix.smul_mul, mul_sub, mul_one, hHd, sub_self, zero_smul]
  have hplus : (z • H) * Pplus = z • Pplus := by
    simp only [Pplus, Matrix.smul_mul, Matrix.mul_smul, mul_add, hHd, hHH]
    module
  have hminus : (z • H) * Pminus = (-z) • Pminus := by
    simp only [Pminus, Matrix.smul_mul, Matrix.mul_smul, mul_sub, hHd, hHH,
      neg_smul, ← smul_neg, neg_sub]
    module
  have hsum : P₀ + Pplus + Pminus = 1 := by
    dsimp only [P₀, Pplus, Pminus]
    module
  have hp : Complex.exp z = Complex.cos t - Complex.I * Complex.sin t := by
    rw [show z = (-(t : ℂ)) * Complex.I by dsimp [z]; ring,
      Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    ring
  have hm : Complex.exp (-z) = Complex.cos t + Complex.I * Complex.sin t := by
    rw [show -z = (t : ℂ) * Complex.I by dsimp [z]; ring, Complex.exp_mul_I, mul_comm (Complex.sin t)]
  change NormedSpace.exp ((t : ℂ) • ((-Complex.I) • H)) = _
  rw [smul_smul, mul_comm (t : ℂ)]
  change NormedSpace.exp (z • H) = _
  calc
    _ = NormedSpace.exp (z • H) * (P₀ + Pplus + Pminus) := by rw [hsum, mul_one]
    _ = P₀ + Complex.exp z • Pplus + Complex.exp (-z) • Pminus := by
      rw [mul_add, mul_add, matrix_exp_mul_of_eigenmatrix _ _ _ h₀,
        matrix_exp_mul_of_eigenmatrix _ _ _ hplus, matrix_exp_mul_of_eigenmatrix _ _ _ hminus,
        Complex.exp_zero, one_smul]
    _ = _ := by
      rw [hp, hm]
      dsimp only [P₀, Pplus, Pminus]
      module

/-- The phase of each configuration in the real basis used for the cut evolution. -/
def occupationPhase (x : Configuration L) : ℂ := ∏ j : Site L, if x j then -Complex.I else 1

private theorem norm_occupationPhase (x : Configuration L) : ‖occupationPhase x‖ = 1 := by
  rw [occupationPhase, norm_prod]
  exact Finset.prod_eq_one fun j _ => by cases x j <;> simp

private theorem occupationPhase_self (x : Configuration L) :
    (starRingEnd ℂ) (occupationPhase x) * occupationPhase x = 1 := by
  rw [Complex.conj_mul', norm_occupationPhase]
  norm_num

private theorem occupationPhase_flip (j : Site L) (y : Configuration L) :
    (starRingEnd ℂ) (occupationPhase (flipAt y j)) * occupationPhase y =
      if y j then -Complex.I else Complex.I := by
  let F (x : Configuration L) (k : Site L) : ℂ := if x k then -Complex.I else 1
  let p := ∏ k ∈ (Finset.univ : Finset (Site L)).erase j, F y k
  have hnorm : ‖p‖ = 1 := by
    dsimp only [p]
    rw [norm_prod]
    exact Finset.prod_eq_one fun k _ => by by_cases hk : y k = true <;> simp [F, hk]
  have hp : (starRingEnd ℂ) p * p = 1 := by rw [Complex.conj_mul', hnorm]; norm_num
  have hsplit (x : Configuration L) :
      occupationPhase x = F x j * ∏ k ∈ (Finset.univ : Finset (Site L)).erase j, F x k :=
    (Finset.mul_prod_erase _ (F x) (Finset.mem_univ j)).symm
  have he : (∏ k ∈ (Finset.univ : Finset (Site L)).erase j, F (flipAt y j) k) = p := by
    apply Finset.prod_congr rfl
    intro k hk
    simp only [F, flipAt_other _ (Finset.mem_erase.mp hk).1]
  rw [hsplit (flipAt y j), hsplit y, he]
  change (starRingEnd ℂ) (F (flipAt y j) j * p) * (F y j * p) = _
  rw [map_mul]
  have hprod : (starRingEnd ℂ) (F (flipAt y j) j) * (starRingEnd ℂ) p * (F y j * p) =
      ((starRingEnd ℂ) p * p) * ((starRingEnd ℂ) (F (flipAt y j) j) * F y j) := by ring
  rw [hprod, hp, one_mul]
  simp only [F, flipAt_same]
  cases y j <;> simp

def occupationGauge (L : ℕ) : FullMatrix L := Matrix.diagonal occupationPhase

def inRotationBasis (A : FullMatrix L) : FullMatrix L :=
  (occupationGauge L)ᴴ * A * occupationGauge L

theorem rotationBasis_entry (A : FullMatrix L) (x y : Configuration L) :
    inRotationBasis A x y = (starRingEnd ℂ) (occupationPhase x) * A x y * occupationPhase y := by
  simp only [inRotationBasis, occupationGauge, Matrix.diagonal_conjTranspose,
    Matrix.mul_diagonal, Matrix.diagonal_mul, Pi.star_apply]
  rfl

theorem local_rotation_entry (hL : 2 ≤ L) (j : Site L) (t : ℝ) (x y : Configuration L) :
    inRotationBasis (matrixFlow (realtimeGenerator (fullFlipTerm j)) t) x y =
      (if x = y then if canFlip y j then Complex.cos t else 1 else 0) +
        (if canFlip y j ∧ x = flipAt y j then
          if y j then -Complex.sin t else Complex.sin t else 0) := by
  have hne (y : Configuration L) : y ≠ flipAt y j :=
    fun e => flipAt_ne y j (congrFun e.symm j)
  rw [rotationBasis_entry, fullFlipTerm_flow_formula hL j t]
  by_cases he : x = y
  · subst x
    have hd : (starRingEnd ℂ) (occupationPhase y) * occupationPhase y = 1 := occupationPhase_self y
    have hc (c : ℂ) : (starRingEnd ℂ) (occupationPhase y) * c * occupationPhase y = c := by
      rw [mul_right_comm, hd, one_mul]
    by_cases hf : canFlip y j <;> simp [fullFlipTerm, flippableDiagonal, hf, hne, hc, hd]
  · by_cases hf : canFlip y j ∧ x = flipAt y j
    · obtain ⟨hf, rfl⟩ := hf
      have hprod := occupationPhase_flip j y
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne he,
        flippableDiagonal, Matrix.diagonal_apply_ne _ he, zero_add, fullFlipTerm, hf, and_true,
        ite_true, smul_eq_mul, mul_one, mul_zero, he, ite_false]
      rw [show (starRingEnd ℂ) (occupationPhase (flipAt y j)) * (-Complex.I * Complex.sin t) *
        occupationPhase y =
        ((starRingEnd ℂ) (occupationPhase (flipAt y j)) * occupationPhase y) *
          (-Complex.I * Complex.sin t) by ring, hprod]
      by_cases hy : y j = true
      · rw [ite_eq_left hy, ite_eq_left hy]
        calc
          _ = (Complex.I * Complex.I) * Complex.sin t := by ring
          _ = _ := by rw [Complex.I_mul_I, neg_one_mul]
      · rw [ite_eq_right hy, ite_eq_right hy]
        calc
          _ = -(Complex.I * Complex.I) * Complex.sin t := by ring
          _ = _ := by rw [Complex.I_mul_I, neg_neg, one_mul]
    · simp [Matrix.one_apply_ne he, flippableDiagonal, fullFlipTerm, he, hf]

theorem local_rotation_mulVec (hL : 2 ≤ L) (j : Site L) (t : ℝ)
    (v : Configuration L → ℂ) (x : Configuration L) :
    (inRotationBasis (matrixFlow (realtimeGenerator (fullFlipTerm j)) t)).mulVec v x =
      if canFlip x j then Complex.cos t * v x +
        (if x j then Complex.sin t else -Complex.sin t) * v (flipAt x j) else v x := by
  have hoff (y : Configuration L) :
      (if canFlip y j ∧ x = flipAt y j then
        (if y j then -Complex.sin t else Complex.sin t) * v y else 0) =
      if y = flipAt x j then
        if canFlip x j then (if x j then Complex.sin t else -Complex.sin t) * v y else 0
      else 0 := by
    by_cases h : y = flipAt x j
    · subst y
      simp only [eq_self, ite_true, canFlip_flipAt hL, flipAt_flipAt, and_true, flipAt_same]
      cases x j <;> rfl
    · have hn : x ≠ flipAt y j := fun e => h (by rw [e, flipAt_flipAt])
      simp only [h, ite_false, hn, and_false]
  rw [Matrix.mulVec, dotProduct]
  simp_rw [local_rotation_entry hL j t x, add_mul, ite_mul, zero_mul]
  simp_rw [ite_mul] at hoff
  simp_rw [hoff]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ite_true]
  by_cases hf : canFlip x j <;> simp [hf]

def realRotationUpdate (j : Site L) (t : ℝ) (v : Configuration L → ℝ) (x : Configuration L) : ℝ :=
  if canFlip x j then Real.cos t * v x +
    (if x j then Real.sin t else -Real.sin t) * v (flipAt x j) else v x

theorem local_rotation_real_update (hL : 2 ≤ L) (j : Site L) (t : ℝ)
    (v : Configuration L → ℝ) (x : Configuration L) :
    (inRotationBasis (matrixFlow (realtimeGenerator (fullFlipTerm j)) t)).mulVec
      (fun y => (v y : ℂ)) x = (realRotationUpdate j t v x : ℂ) := by
  rw [local_rotation_mulVec hL]
  unfold realRotationUpdate
  by_cases hf : canFlip x j
  · cases x j <;> simp [hf]
  · simp [hf]

end PXP


open Matrix
open scoped Classical Function Matrix.Norms.L2Operator

noncomputable section
namespace PXP

private theorem occupationGauge_mul_conjTranspose (L : ℕ) :
    occupationGauge L * (occupationGauge L)ᴴ = 1 := by
  unfold occupationGauge
  rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  ext x y
  rw [Matrix.diagonal_apply, Matrix.one_apply]
  split
  · change occupationPhase x * (starRingEnd ℂ) (occupationPhase x) = 1
    rw [mul_comm, occupationPhase_self]
  · rfl

private theorem occupationGauge_conjTranspose_mul (L : ℕ) :
    (occupationGauge L)ᴴ * occupationGauge L = 1 := by
  unfold occupationGauge
  rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  ext x y
  rw [Matrix.diagonal_apply, Matrix.one_apply]
  split
  · exact occupationPhase_self x
  · rfl

theorem inRotationBasis_one {L : ℕ} : inRotationBasis (1 : FullMatrix L) = 1 := by
  rw [inRotationBasis, mul_one, occupationGauge_conjTranspose_mul]

theorem inRotationBasis_mul {L : ℕ} (A B : FullMatrix L) :
    inRotationBasis (A * B) = inRotationBasis A * inRotationBasis B := by
  unfold inRotationBasis
  let D := occupationGauge L
  change Dᴴ * (A * B) * D = Dᴴ * A * D * (Dᴴ * B * D)
  calc
    _ = Dᴴ * A * (D * Dᴴ) * B * D := by rw [occupationGauge_mul_conjTranspose]; noncomm_ring
    _ = _ := by noncomm_ring

theorem inRotationBasis_sub {L : ℕ} (A B : FullMatrix L) :
    inRotationBasis (A - B) = inRotationBasis A - inRotationBasis B := by
  simp only [inRotationBasis, mul_sub, sub_mul]

theorem inRotationBasis_norm_le {L : ℕ} (A : FullMatrix L) : ‖inRotationBasis A‖ ≤ ‖A‖ := by
  let D := occupationGauge L
  have hD : ‖D‖ = 1 := by
    apply CStarRing.norm_of_mem_unitary
    exact Unitary.mem_iff.mpr ⟨occupationGauge_conjTranspose_mul L, occupationGauge_mul_conjTranspose L⟩
  change ‖Dᴴ * A * D‖ ≤ ‖A‖
  calc
    _ ≤ (‖Dᴴ‖ * ‖A‖) * ‖D‖ := (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ = _ := by rw [Matrix.l2_opNorm_conjTranspose, hD, one_mul, mul_one]

variable {L : ℕ}

def rotationGate (j : Site L) (t : ℝ) : FullMatrix L :=
  inRotationBasis (matrixFlow (realtimeGenerator (fullFlipTerm j)) t)

/-- Sites of one parity listed in increasing order. -/
def cutLayerSites (L : ℕ) (p : Fin 2) : List (Site L) := (cutParityCenters L p).sort

def cutSweepSites (L : ℕ) (p : Fin 2) (reverse : Bool) : List (Site L) :=
  if reverse then (cutLayerSites L p).reverse else cutLayerSites L p

private theorem cutLayer_exp_eq_list (p : Fin 2) (t : ℝ) (l : List (Site L))
    (hl : l.toFinset = cutParityCenters L p) (hnodup : l.Nodup) :
    matrixFlow (realtimeGenerator (cutLayer L p)) t =
      (l.map fun j => matrixFlow (realtimeGenerator (fullFlipTerm j)) t).prod := by
  let S := cutParityCenters L p
  let A (j : Site L) := t • realtimeGenerator (fullFlipTerm j)
  have hc : (S : Set (Site L)).Pairwise (Commute on A) := by
    intro i hi j hj _
    change Commute (t • ((-Complex.I) • fullFlipTerm i)) (t • ((-Complex.I) • fullFlipTerm j))
    exact ((((cutFlip_commute_same_parity p hi hj).smul_left (-Complex.I)).smul_right
      (-Complex.I)).smul_left t).smul_right t
  have hgen : t • realtimeGenerator (cutLayer L p) = ∑ j ∈ S, A j := by
    simp only [realtimeGenerator, cutLayer, Finset.smul_sum, S, A]
  rw [matrixFlow, hgen, Matrix.exp_sum_of_commute _ _ hc]
  change S.noncommProd (NormedSpace.exp ∘ A) _ = (l.map (NormedSpace.exp ∘ A)).prod
  calc
    _ = l.toFinset.noncommProd (NormedSpace.exp ∘ A) _ :=
      Finset.noncommProd_congr hl.symm (fun _ _ => rfl) _
    _ = _ := Finset.noncommProd_toFinset _ _ _ hnodup

private theorem inRotationBasis_list_prod {L : ℕ} (l : List (FullMatrix L)) :
    inRotationBasis l.prod = (l.map inRotationBasis).prod := by
  induction l with
  | nil => exact inRotationBasis_one
  | cons A l ih => rw [List.prod_cons, List.map_cons, List.prod_cons, inRotationBasis_mul, ih]

private theorem cutLayer_rotation_sweep (p : Fin 2) (t : ℝ) (reverse : Bool) :
    inRotationBasis (matrixFlow (realtimeGenerator (cutLayer L p)) t) =
      ((cutSweepSites L p reverse).reverse.map (fun j => rotationGate j t)).prod := by
  rw [cutLayer_exp_eq_list p t (cutSweepSites L p reverse).reverse, inRotationBasis_list_prod,
    List.map_map]
  · rfl
  · cases reverse <;> simp [cutSweepSites, cutLayerSites]
  · cases reverse <;> simp [cutSweepSites, cutLayerSites]

def cutSweepSchedule (L : ℕ) (t : ℝ) (first middle last : Bool) : List (Site L × ℝ) :=
  ((cutSweepSites L 0 first).map fun j => (j, t / 2)) ++
  ((cutSweepSites L 1 middle).map fun j => (j, t)) ++
  ((cutSweepSites L 0 last).map fun j => (j, t / 2))

theorem cut_strang_sweep_circuit (t : ℝ) (first middle last : Bool) :
    inRotationBasis (cutStrangStep L t) =
      ((cutSweepSchedule L t first middle last).reverse.map fun jt => rotationGate jt.1 jt.2).prod := by
  simp only [cutStrangStep, inRotationBasis_mul, cutSweepSchedule, List.reverse_append,
    ← List.map_reverse, List.map_map, List.map_append, List.prod_append, Function.comp_def]
  rw [← mul_assoc]
  exact congrArg₂ (· * ·) (congrArg₂ (· * ·) (cutLayer_rotation_sweep 0 (t / 2) last)
    (cutLayer_rotation_sweep 1 t middle)) (cutLayer_rotation_sweep 0 (t / 2) first)

def cutGateSchedule (L : ℕ) (t : ℝ) : List (Site L × ℝ) := cutSweepSchedule L t false false false

theorem cut_strang_rotation_circuit (t : ℝ) :
    inRotationBasis (cutStrangStep L t) =
      ((cutGateSchedule L t).reverse.map fun jt => rotationGate jt.1 jt.2).prod :=
  cut_strang_sweep_circuit t false false false

private theorem reverse_prod_mulVec_eq_foldl {I J : Type*} [Fintype I] [DecidableEq I]
    (A : J → Matrix I I ℂ) (l : List J) (v : I → ℂ) :
    ((l.reverse.map A).prod).mulVec v = l.foldl (fun w j => (A j).mulVec w) v := by
  induction l generalizing v with
  | nil => simp
  | cons j l ih =>
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, List.prod_append,
      List.prod_cons, List.prod_nil, mul_one, List.foldl_cons, ← Matrix.mulVec_mulVec]
    exact ih _

theorem cut_strang_rotation_apply (t : ℝ) (v : Configuration L → ℂ) :
    (inRotationBasis (cutStrangStep L t)).mulVec v =
      (cutGateSchedule L t).foldl (fun w jt => (rotationGate jt.1 jt.2).mulVec w) v := by
  rw [cut_strang_rotation_circuit]
  exact reverse_prod_mulVec_eq_foldl (fun jt : Site L × ℝ => rotationGate jt.1 jt.2) _ _

theorem cut_strang_sweep_apply (t : ℝ) (first middle last : Bool)
    (v : Configuration L → ℂ) :
    (inRotationBasis (cutStrangStep L t)).mulVec v =
      (cutSweepSchedule L t first middle last).foldl (fun w jt => (rotationGate jt.1 jt.2).mulVec w) v := by
  rw [cut_strang_sweep_circuit t first middle last]
  exact reverse_prod_mulVec_eq_foldl (fun jt : Site L × ℝ => rotationGate jt.1 jt.2) _ _

end PXP


open Matrix
open scoped Classical Matrix.Norms.L2Operator

noncomputable section
namespace PXP

variable {L : ℕ}

private theorem parity_diagonal_square (L : ℕ) :
    (Matrix.diagonal (paritySign (L := L))) * Matrix.diagonal paritySign = 1 := by
  rw [Matrix.diagonal_mul_diagonal]
  ext x y
  simp [Matrix.diagonal_apply, Matrix.one_apply, paritySign_sq]

private theorem cut_parity_negates (S : Finset (Site L)) :
    Matrix.diagonal (paritySign (L := L)) * cutGenerator S *
      Matrix.diagonal paritySign = -cutGenerator S := by
  unfold cutGenerator
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [realtimeGenerator, Matrix.mul_smul, Matrix.smul_mul, parity_conjugates_flipTerm, smul_neg]

private theorem parity_fixes_vacancy (j : Site L) :
    Matrix.diagonal (paritySign (L := L)) * siteVacancy j *
      Matrix.diagonal paritySign = siteVacancy j := by
  unfold siteVacancy
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext x
  rw [mul_right_comm, paritySign_sq, one_mul]

private theorem cut_parity_flips_flow (S : Finset (Site L)) (t : ℝ) :
    Matrix.diagonal (paritySign (L := L)) * matrixFlow (cutGenerator S) t *
      Matrix.diagonal paritySign = matrixFlow (cutGenerator S) (-t) := by
  let J := Matrix.diagonal (paritySign (L := L))
  let X := cutGenerator S
  let U : (FullMatrix L)ˣ := ⟨J, J, parity_diagonal_square L, parity_diagonal_square L⟩
  have he := Matrix.exp_units_conj U (t • X)
  change NormedSpace.exp (J * (t • X) * J) = J * NormedSpace.exp (t • X) * J at he
  have hg : J * (t • X) * J = (-t) • X := by
    rw [Matrix.mul_smul, Matrix.smul_mul, cut_parity_negates, smul_neg, neg_smul]
  rw [hg] at he
  exact he.symm

private theorem vacancy_diagonal_neg (S : Finset (Site L)) (j : Site L)
    (q : Configuration L) (t : ℝ) :
    conjugationDiagonalReal (cutGenerator S) (siteVacancy j) q (-t) =
      conjugationDiagonalReal (cutGenerator S) (siteVacancy j) q t := by
  let J := Matrix.diagonal (paritySign (L := L))
  let X := cutGenerator S
  let P := siteVacancy j
  have h₁ : matrixFlow X (-t) = J * matrixFlow X t * J := (cut_parity_flips_flow S t).symm
  have h₂ : matrixFlow X t = J * matrixFlow X (-t) * J := by
    simpa only [neg_neg] using (cut_parity_flips_flow S (-t)).symm
  have hconj : matrixConjugation X (-t) P = J * matrixConjugation X t P * J := by
    simp only [matrixConjugation, neg_neg]
    calc
      _ = (J * matrixFlow X t * J) * P * (J * matrixFlow X (-t) * J) := by rw [← h₁, ← h₂]
      _ = J * (matrixFlow X t * (J * P * J) * matrixFlow X (-t)) * J := by noncomm_ring
      _ = _ := by rw [parity_fixes_vacancy]
  change ((matrixConjugation X (-t) P) q q).re = ((matrixConjugation X t P) q q).re
  rw [hconj]
  dsimp only [J]
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_right_comm, paritySign_sq, one_mul]

private theorem vacancy_gram (j : Site L) : (siteVacancy j)ᴴ * siteVacancy j = siteVacancy j := by
  rw [siteVacancy, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  congr 1
  funext x
  by_cases h : x j = false <;> simp [h]

private theorem inRotationBasis_vacancy (j : Site L) :
    inRotationBasis (siteVacancy j) = siteVacancy j := by
  ext x y
  rw [rotationBasis_entry, siteVacancy, Matrix.diagonal_apply]
  split
  · rename_i he
    subst y
    rw [mul_right_comm, occupationPhase_self, one_mul]
  · simp

private theorem inRotationBasis_diagonal_entry (A : FullMatrix L) (x : Configuration L) :
    inRotationBasis A x x = A x x := by
  rw [rotationBasis_entry, mul_right_comm, occupationPhase_self, one_mul]

private theorem matrixFlow_conjTranspose_of_skew {I : Type*} [Fintype I] [DecidableEq I]
    (X : Matrix I I ℂ) (hX : star X = -X) (t : ℝ) :
    (matrixFlow X t)ᴴ = matrixFlow X (-t) := by
  change star (NormedSpace.exp (t • X)) = NormedSpace.exp ((-t) • X)
  rw [NormedSpace.star_exp, star_smul, star_trivial, hX, smul_neg, neg_smul]

private theorem norm_sq_mulVec_single_of_gram {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (q : I) :
    ‖WithLp.toLp 2 (A.mulVec (Pi.single q 1))‖ ^ 2 = ((Aᴴ * A) q q).re := by
  rw [Matrix.mulVec_single_one, EuclideanSpace.norm_sq_eq, Matrix.mul_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  change ‖A i q‖ ^ 2 = ((starRingEnd ℂ) (A i q) * A i q).re
  rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

private theorem vacancy_diagonal_eq_rotation_probability (hL : 2 ≤ L) (S : Finset (Site L))
    (j : Site L) (q : Configuration L) (t : ℝ) :
    let P := siteVacancy j
    let U := inRotationBasis (matrixFlow (cutGenerator S) t)
    conjugationDiagonalReal (cutGenerator S) P q t =
      ‖WithLp.toLp 2 ((P * U).mulVec (Pi.single q 1))‖ ^ 2 := by
  let X := cutGenerator S
  let P := siteVacancy j
  let E := matrixFlow X t
  let U := inRotationBasis E
  change conjugationDiagonalReal X P q t = ‖WithLp.toLp 2 ((P * U).mulVec (Pi.single q 1))‖ ^ 2
  have hAdj : (inRotationBasis E)ᴴ = inRotationBasis Eᴴ := by
    simp [inRotationBasis, Matrix.conjTranspose_mul, mul_assoc]
  have hskew := cutGenerator_skew hL S
  rw [← vacancy_diagonal_neg S j q t, norm_sq_mulVec_single_of_gram, Matrix.conjTranspose_mul]
  simp only [conjugationDiagonalReal, matrixConjugation, neg_neg]
  change ((matrixFlow X (-t) * P * E) q q).re = ((Uᴴ * Pᴴ * (P * U)) q q).re
  have hg : Uᴴ * Pᴴ * (P * U) = Uᴴ * P * U := by
    rw [mul_assoc Uᴴ, ← mul_assoc Pᴴ P U, vacancy_gram]
    rw [mul_assoc]
  rw [hg]
  change _ = (((inRotationBasis E)ᴴ * P * inRotationBasis E) q q).re
  have hProd : (inRotationBasis E)ᴴ * P * inRotationBasis E =
      inRotationBasis (matrixFlow X (-t) * P * E) := by
    rw [hAdj]
    change inRotationBasis ((matrixFlow X t)ᴴ) * P * inRotationBasis E =
      inRotationBasis (matrixFlow X (-t) * P * E)
    rw [matrixFlow_conjTranspose_of_skew X hskew t, inRotationBasis_mul, inRotationBasis_mul,
      inRotationBasis_vacancy j]
  rw [hProd, inRotationBasis_diagonal_entry]

theorem cutVacancyAt_eq_rotation_probability (hL : 2 ≤ L) (j : Site L) (t : ℝ) :
    let q := evenSpinEmbed L (fun _ => true)
    let P := siteVacancy j
    let U := inRotationBasis (matrixFlow (cutGenerator (centersIn L 1 (L - 2))) t)
    cutVacancyAt j t = ‖WithLp.toLp 2 ((P * U).mulVec (Pi.single q 1))‖ ^ 2 :=
  vacancy_diagonal_eq_rotation_probability hL (centersIn L 1 (L - 2)) j
    (evenSpinEmbed L (fun _ => true)) t

theorem cutVacancy_eq_rotation_probability (t : ℝ) :
    let q := evenSpinEmbed 73 (fun _ => true)
    let P := siteVacancy (36 : Site 73)
    let U := inRotationBasis (matrixFlow (cutGenerator (centersIn 73 1 71)) t)
    cutVacancy t = ‖WithLp.toLp 2 ((P * U).mulVec (Pi.single q 1))‖ ^ 2 :=
  cutVacancyAt_eq_rotation_probability (by decide : 2 ≤ 73) (36 : Site 73) t

end PXP


open Matrix
open scoped Classical InnerProductSpace Matrix.Norms.L2Operator

noncomputable section
namespace PXPRevival

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

omit [DecidableEq I] in
theorem l2_opNorm_le_sqrt_entrySquares {𝕜 : Type*} [RCLike 𝕜] (A : Matrix I J 𝕜) :
    ‖A‖ ≤ Real.sqrt (∑ i, ∑ j, ‖A i j‖ ^ 2) := by
  let s := ∑ i, ∑ j, ‖A i j‖ ^ 2
  have hs : 0 ≤ s := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  let C := Real.sqrt s
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  have hCsq : C ^ 2 = s := Real.sq_sqrt hs
  change ‖A‖ ≤ C
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro v
  change ‖WithLp.toLp 2 (A.mulVec v)‖ ≤ C * ‖v‖
  have hrow (i : I) : ‖(A.mulVec v) i‖ ^ 2 ≤ (∑ j, ‖A i j‖ ^ 2) * ‖v‖ ^ 2 := by
    rw [Matrix.mulVec, dotProduct, EuclideanSpace.norm_sq_eq]
    calc
      _ ≤ (∑ j, ‖A i j‖ * ‖v j‖) ^ 2 := by
        apply pow_le_pow_left₀ (norm_nonneg _)
        simpa only [norm_mul] using norm_sum_le (Finset.univ : Finset J) (fun j => A i j * v j)
      _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  apply le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hC (norm_nonneg _))
  rw [EuclideanSpace.norm_sq_eq, mul_pow, hCsq]
  change (∑ i, ‖(A.mulVec v) i‖ ^ 2) ≤ s * ‖v‖ ^ 2
  calc
    _ ≤ ∑ i, (∑ j, ‖A i j‖ ^ 2) * ‖v‖ ^ 2 := Finset.sum_le_sum fun i _ => hrow i
    _ = _ := by rw [Finset.sum_mul]

omit [DecidableEq I] [DecidableEq J] in
private theorem gram_vector_norm_sq (Q : Matrix I J ℂ) (v : EuclideanSpace ℂ J) :
    ‖WithLp.toLp 2 (Q.mulVec v)‖ ^ 2 =
      (⟪v, WithLp.toLp 2 ((Qᴴ * Q).mulVec v)⟫_ℂ).re := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), EuclideanSpace.inner_eq_star_dotProduct,
    EuclideanSpace.inner_eq_star_dotProduct]
  change ((Q.mulVec v) ⬝ᵥ star (Q.mulVec v)).re = ((Qᴴ * Q).mulVec v ⬝ᵥ star (WithLp.ofLp v)).re
  rw [dotProduct_comm (Q.mulVec v), dotProduct_comm ((Qᴴ * Q).mulVec v),
    Matrix.star_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec, ← Matrix.mulVec_mulVec]

omit [DecidableEq I] in
theorem norm_sq_difference_le_gram_error (Q : Matrix I J ℂ) (v : EuclideanSpace ℂ J) :
    |‖WithLp.toLp 2 (Q.mulVec v)‖ ^ 2 - ‖v‖ ^ 2| ≤ ‖Qᴴ * Q - 1‖ * ‖v‖ ^ 2 := by
  let D := Qᴴ * Q - 1
  let w := WithLp.toLp 2 (D.mulVec v)
  have hw : w = WithLp.toLp 2 ((Qᴴ * Q).mulVec v) - v := by
    change WithLp.toLp 2 ((Qᴴ * Q - 1).mulVec v) = _
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    rfl
  have he : (⟪v, w⟫_ℂ).re = ‖WithLp.toLp 2 (Q.mulVec v)‖ ^ 2 - ‖v‖ ^ 2 := by
    have hh : (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) v
    rw [hw, inner_sub_right, Complex.sub_re, hh, gram_vector_norm_sq]
  rw [← he]
  calc
    _ ≤ ‖⟪v, w⟫_ℂ‖ := Complex.abs_re_le_norm _
    _ ≤ ‖v‖ * ‖w‖ := norm_inner_le_norm _ _
    _ ≤ ‖v‖ * (‖D‖ * ‖v‖) := mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mulVec D v) (norm_nonneg _)
    _ = _ := by dsimp only [D]; ring

omit [DecidableEq I] in
theorem approx_isometry_norm_sq_bounds (Q : Matrix I J ℂ)
    (v : EuclideanSpace ℂ J) (δ : ℝ) (hδ : ‖Qᴴ * Q - 1‖ ≤ δ) :
    (1 - δ) * ‖v‖ ^ 2 ≤ ‖WithLp.toLp 2 (Q.mulVec v)‖ ^ 2 ∧
      ‖WithLp.toLp 2 (Q.mulVec v)‖ ^ 2 ≤ (1 + δ) * ‖v‖ ^ 2 := by
  have h := (norm_sq_difference_le_gram_error Q v).trans
    (mul_le_mul_of_nonneg_right hδ (sq_nonneg _))
  obtain ⟨h₁, h₂⟩ := abs_le.mp h
  constructor <;> nlinarith only [h₁, h₂]

def frobeniusSq {𝕜 : Type*} [Norm 𝕜] (A : Matrix I J 𝕜) : ℝ :=
  ∑ i, ∑ j, ‖A i j‖ ^ 2

omit [DecidableEq I] in
theorem frobeniusSq_mul_le_left {K 𝕜 : Type*} [Fintype K] [DecidableEq K] [RCLike 𝕜]
    (A : Matrix I J 𝕜) (B : Matrix J K 𝕜) :
    frobeniusSq (A * B) ≤ ‖A‖ ^ 2 * frobeniusSq B := by
  have hcol (k : K) :
      (∑ i, ‖(A * B) i k‖ ^ 2) ≤ ‖A‖ ^ 2 * ∑ j, ‖B j k‖ ^ 2 := by
    let v := WithLp.toLp 2 (B.col k)
    have h := Matrix.l2_opNorm_mulVec A v
    have hn := pow_le_pow_left₀ (norm_nonneg _) h 2
    change ‖WithLp.toLp 2 (A.mulVec (B.col k))‖ ^ 2 ≤ (‖A‖ * ‖v‖) ^ 2 at hn
    simpa only [mul_pow, EuclideanSpace.norm_sq_eq, WithLp.ofLp_toLp, Matrix.col,
      Matrix.transpose_apply, Matrix.mulVec, Matrix.mul_apply, dotProduct, v] using hn
  unfold frobeniusSq
  rw [Finset.sum_comm, show (∑ j : J, ∑ k : K, ‖B j k‖ ^ 2) =
      ∑ k : K, ∑ j : J, ‖B j k‖ ^ 2 from Finset.sum_comm, Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => hcol k

omit [DecidableEq I] [DecidableEq J] in
@[simp] theorem frobeniusSq_conjTranspose {𝕜 : Type*} [RCLike 𝕜] (A : Matrix I J 𝕜) :
    frobeniusSq Aᴴ = frobeniusSq A := by
  simp only [frobeniusSq, Matrix.conjTranspose_apply, norm_star]
  exact Finset.sum_comm

theorem frobeniusSq_mul_le_right {K 𝕜 : Type*} [Fintype K] [DecidableEq K] [RCLike 𝕜]
    (A : Matrix I J 𝕜) (B : Matrix J K 𝕜) :
    frobeniusSq (A * B) ≤ frobeniusSq A * ‖B‖ ^ 2 := by
  rw [← frobeniusSq_conjTranspose (A * B), Matrix.conjTranspose_mul, mul_comm]
  have h := frobeniusSq_mul_le_left Bᴴ Aᴴ
  rw [Matrix.l2_opNorm_conjTranspose, frobeniusSq_conjTranspose] at h
  exact h

theorem frobeniusSq_sandwich_bound {K M 𝕜 : Type*} [Fintype K] [DecidableEq K] [Fintype M] [DecidableEq M]
    [RCLike 𝕜] (A : Matrix I J 𝕜) (E : Matrix J K 𝕜) (B : Matrix K M 𝕜) :
    frobeniusSq (A * E * B) ≤ (‖A‖ * ‖B‖) ^ 2 * frobeniusSq E := calc
  _ ≤ frobeniusSq (A * E) * ‖B‖ ^ 2 := frobeniusSq_mul_le_right _ _
  _ ≤ (‖A‖ ^ 2 * frobeniusSq E) * ‖B‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (frobeniusSq_mul_le_left _ _) (sq_nonneg _)
  _ = _ := by ring

theorem canonical_environment_error_product {n : ℕ} (hn : n ≤ 73) :
    (99 / 100 : ℝ) ^ 2 ≤ (1 - 1 / 131072 : ℝ) ^ n ∧
      (1 + 1 / 131072 : ℝ) ^ n ≤ (101 / 100 : ℝ) ^ 2 := by
  have hm : (1 - 1 / 131072 : ℝ) ^ 73 ≤ (1 - 1 / 131072 : ℝ) ^ n := by
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
  have hp : (1 + 1 / 131072 : ℝ) ^ n ≤ (1 + 1 / 131072 : ℝ) ^ 73 := by
    exact pow_le_pow_right₀ (by norm_num) hn
  exact ⟨(by norm_num : (99 / 100 : ℝ) ^ 2 ≤ (1 - 1 / 131072 : ℝ) ^ 73).trans hm,
    hp.trans (by norm_num)⟩

end PXPRevival


open Matrix
open scoped Classical Matrix.Norms.L2Operator

noncomputable section
namespace PXP

variable {L : ℕ}

abbrev CutState (L : ℕ) := EuclideanSpace ℂ (Configuration L)

def cutInitialState (L : ℕ) : CutState L :=
  EuclideanSpace.single (evenSpinEmbed L fun _ => true) 1

private def rotationPowerState {L : ℕ} (A : FullMatrix L) (n : ℕ)
    (v : EuclideanSpace ℂ (Configuration L)) : EuclideanSpace ℂ (Configuration L) :=
  WithLp.toLp 2 ((inRotationBasis (A ^ n)).mulVec v)

private theorem rotationPowerState_succ {L : ℕ} (A : FullMatrix L) (n : ℕ)
    (v : EuclideanSpace ℂ (Configuration L)) :
    (rotationPowerState A (n + 1) v).ofLp =
      (inRotationBasis A).mulVec (rotationPowerState A n v).ofLp := by
  simp only [rotationPowerState, WithLp.ofLp_toLp, pow_succ', inRotationBasis_mul,
    ← Matrix.mulVec_mulVec]

def cutSplitState (L : ℕ) (h : ℝ) (n : ℕ) : CutState L :=
  rotationPowerState (cutStrangStep L h) n (cutInitialState L)

theorem cutSplitState_zero (L : ℕ) (h : ℝ) : cutSplitState L h 0 = cutInitialState L := by
  simp only [cutSplitState, rotationPowerState, pow_zero, inRotationBasis_one, Matrix.one_mulVec,
    WithLp.toLp_ofLp]

theorem cutSplitState_succ (L : ℕ) (h : ℝ) (n : ℕ) :
    (cutSplitState L h (n + 1)).ofLp =
      (cutGateSchedule L h).foldl (fun w jt => (rotationGate jt.1 jt.2).mulVec w)
        (cutSplitState L h n).ofLp := by
  simp only [cutSplitState, rotationPowerState_succ, cut_strang_rotation_apply]

def rotationAction (gate : Site L × ℝ) : CutState L →L[ℂ] CutState L :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (rotationGate gate.1 gate.2)

theorem rotationAction_dist_le (hL : 2 ≤ L) (gate : Site L × ℝ) (v w : CutState L) :
    ‖rotationAction gate v - rotationAction gate w‖ ≤ ‖v - w‖ := by
  have hu : ‖rotationGate gate.1 gate.2‖ ≤ 1 := by
    refine (inRotationBasis_norm_le _).trans ?_
    rw [CStarRing.norm_of_mem_unitary (matrixFlow_unitary_of_skew _
      (realtimeGenerator_skew (fullFlipTerm_isHermitian hL _)) _)]
  have hn : ‖rotationAction gate‖ ≤ 1 := by
    unfold rotationAction
    rwa [Matrix.l2_opNorm_toEuclideanCLM]
  rw [← map_sub]
  exact ((rotationAction gate).le_opNorm (v - w)).trans (mul_le_of_le_one_left (norm_nonneg _) hn)

def applyRotationSchedule (schedule : List (Site L × ℝ)) (v : CutState L) : CutState L :=
  schedule.foldl (fun w gate => rotationAction gate w) v

theorem applyRotationSchedule_dist_le (hL : 2 ≤ L) (schedule : List (Site L × ℝ)) (v w : CutState L) :
    ‖applyRotationSchedule schedule v - applyRotationSchedule schedule w‖ ≤ ‖v - w‖ := by
  induction schedule generalizing v w with
  | nil => exact le_rfl
  | cons gate tail ih =>
    exact (ih (rotationAction gate v) (rotationAction gate w)).trans (rotationAction_dist_le hL gate v w)

/-- Each local update supplies a bound on its error against the exact rotation
on the current approximate state. -/
inductive RotationTrace (L : ℕ) : List (Site L × ℝ) → CutState L → CutState L → ℝ → Prop
  | nil (v : CutState L) : RotationTrace L [] v v 0
  | cons {gate tail v next w error remaining} (localError : ‖next - rotationAction gate v‖ ≤ error)
      (rest : RotationTrace L tail next w remaining) : RotationTrace L (gate :: tail) v w (error + remaining)

theorem RotationTrace.error_bound (hL : 2 ≤ L) {schedule : List (Site L × ℝ)} {v w : CutState L}
    {error : ℝ} (trace : RotationTrace L schedule v w error) :
    ‖w - applyRotationSchedule schedule v‖ ≤ error := by
  induction trace with
  | nil v => simp [applyRotationSchedule]
  | @cons gate tail v next w error remaining hlocal _ ih =>
    let x := applyRotationSchedule tail next
    let y := applyRotationSchedule tail (rotationAction gate v)
    have h := (applyRotationSchedule_dist_le hL tail next (rotationAction gate v)).trans hlocal
    change ‖w - y‖ ≤ error + remaining
    calc
      _ = ‖(w - x) + (x - y)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖w - x‖ + ‖x - y‖ := norm_add_le _ _
      _ ≤ remaining + error := add_le_add ih h
      _ = _ := add_comm _ _

private theorem applyRotationSchedule_ofLp (schedule : List (Site L × ℝ)) (v : CutState L) :
    (applyRotationSchedule schedule v).ofLp =
      schedule.foldl (fun w gate => (rotationGate gate.1 gate.2).mulVec w) v.ofLp := by
  induction schedule generalizing v with
  | nil => rfl
  | cons gate tail ih => exact ih (rotationAction gate v)

theorem cutSplitState_succ_sweep (L : ℕ) (h : ℝ) (n : ℕ) (first middle last : Bool) :
    cutSplitState L h (n + 1) = applyRotationSchedule (cutSweepSchedule L h first middle last)
      (cutSplitState L h n) := by
  rw [WithLp.ext_iff, applyRotationSchedule_ofLp]
  simp only [cutSplitState, rotationPowerState_succ, cut_strang_sweep_apply h first middle last]

private theorem mulVec_toLp_of_product {I : Type*} [Fintype I] [DecidableEq I]
    (A B : Matrix I I ℂ) (v : EuclideanSpace ℂ I) :
    WithLp.toLp 2 ((A * B).mulVec v) =
      Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ) A (WithLp.toLp 2 (B.mulVec v)) := by
  rw [← Matrix.mulVec_mulVec]
  rfl

private theorem toEuclideanCLM_norm_le_one {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (hA : ‖A‖ ≤ 1) :
    ‖Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ) A‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_toEuclideanCLM]
  exact hA

private theorem norm_projected_le_of_two_errors {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] (P : E →L[ℂ] E) (hP : ‖P‖ ≤ 1)
    (v w z : E) (a b : ℝ) (ha : ‖v - w‖ ≤ a) (hb : ‖w - z‖ ≤ b) :
    ‖P v‖ - a - b ≤ ‖P z‖ := by
  have hd : ‖P v - P z‖ ≤ a + b := by
    rw [← map_sub]
    calc
      _ ≤ ‖P‖ * ‖v - z‖ := P.le_opNorm _
      _ ≤ ‖v - z‖ := mul_le_of_le_one_left (norm_nonneg _) hP
      _ = ‖(v - w) + (w - z)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖v - w‖ + ‖w - z‖ := norm_add_le _ _
      _ ≤ _ := add_le_add ha hb
  have hh := norm_le_insert' (P v) (P z)
  linarith only [hh, hd]

theorem cutVacancyAt_sqrt_lower_of_state_error (hL : 3 ≤ L) (j : Site L) (h : ℝ) (hh : 0 ≤ h) (n : ℕ)
    (v : CutState L) (err : ℝ) (hv : ‖v - cutSplitState L h n‖ ≤ err) :
    ‖WithLp.toLp 2 ((siteVacancy j).mulVec v)‖ - err - (n : ℝ) * ((L - 3 : ℕ) : ℝ) * h^3 ≤
      Real.sqrt (cutVacancyAt j ((n : ℝ) * h)) := by
  let t := (n : ℝ) * h
  let P := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Configuration L) (siteVacancy j)
  let S := inRotationBasis (cutStrangStep L h ^ n)
  let E := inRotationBasis (matrixFlow (cutGenerator (centersIn L 1 (L - 2))) t)
  let z : CutState L := WithLp.toLp 2 (E.mulVec (cutInitialState L))
  have hP : ‖P‖ ≤ 1 :=
    toEuclideanCLM_norm_le_one (I := Configuration L) (siteVacancy j)
      (siteVacancy_norm_le j)
  have hM : ‖S - E‖ ≤ (n : ℝ) * ((L - 3 : ℕ) : ℝ) * h^3 := by
    change ‖inRotationBasis (cutStrangStep L h ^ n) -
      inRotationBasis (matrixFlow (cutGenerator (centersIn L 1 (L - 2))) t)‖ ≤ _
    rw [← inRotationBasis_sub]
    exact (inRotationBasis_norm_le _).trans (cut_strang_iterate_error_at hL h hh n)
  have hv₀ : ‖cutInitialState L‖ = 1 := by simp [cutInitialState]
  have hz : ‖cutSplitState L h n - z‖ ≤ (n : ℝ) * ((L - 3 : ℕ) : ℝ) * h^3 := by
    have hm := Matrix.l2_opNorm_mulVec (S - E) (cutInitialState L)
    change ‖WithLp.toLp 2 ((S - E).mulVec (cutInitialState L))‖ ≤ ‖S - E‖ * ‖cutInitialState L‖ at hm
    rw [Matrix.sub_mulVec, hv₀, mul_one] at hm
    exact hm.trans hM
  have hpz : cutVacancyAt j t = ‖P z‖ ^ 2 := by
    have h := cutVacancyAt_eq_rotation_probability (by omega : 2 ≤ L) j t
    change cutVacancyAt j t = ‖WithLp.toLp 2
      ((siteVacancy j * E).mulVec (cutInitialState L))‖ ^ 2 at h
    rw [mulVec_toLp_of_product] at h
    exact h
  rw [hpz, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
  exact norm_projected_le_of_two_errors P hP v (cutSplitState L h n) z err
    ((n : ℝ) * ((L - 3 : ℕ) : ℝ) * h^3) hv hz

theorem cutVacancy_sqrt_lower_of_state_error (h : ℝ) (hh : 0 ≤ h) (n : ℕ)
    (v : CutState 73) (err : ℝ) (hv : ‖v - cutSplitState 73 h n‖ ≤ err) :
    ‖WithLp.toLp 2 ((siteVacancy (36 : Site 73)).mulVec v)‖ - err - (n : ℝ) * 70 * h^3 ≤
      Real.sqrt (cutVacancy ((n : ℝ) * h)) :=
  cutVacancyAt_sqrt_lower_of_state_error (by decide : 3 ≤ 73) (36 : Site 73) h hh n v err hv

end PXP


namespace PXPRevival

def radixPack (base : ℕ) : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n + 1, a => a 0 + base * radixPack base n (fun i => a (i + 1))

def radixDigit (base k payload : ℕ) : ℕ := (payload / base ^ k) % base

theorem radixPack_eq_sum (base n : ℕ) (a : ℕ → ℕ) :
    radixPack base n a = ∑ i ∈ Finset.range n, a i * base ^ i := by
  induction n generalizing a with
  | zero => simp [radixPack]
  | succ n ih =>
    rw [radixPack, ih, Finset.sum_range_succ', Finset.mul_sum]
    simp only [pow_zero, mul_one]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_succ]
    ring

theorem radixDigit_radixPack (base n k : ℕ) (a : ℕ → ℕ)
    (hbase : 0 < base) (hk : k < n) (ha : ∀ i < n, a i < base) :
    radixDigit base k (radixPack base n a) = a k := by
  induction k generalizing n a with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      rw [radixDigit, pow_zero, Nat.div_one, radixPack, Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt (ha 0 (by omega))
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [radixDigit, pow_succ', ← Nat.div_div_eq_div_mul, radixPack,
        Nat.add_mul_div_left _ _ hbase, Nat.div_eq_of_lt (ha 0 (by omega)), zero_add]
      exact ih n (fun i => a (i + 1)) (by omega) (fun i hi => ha _ (by omega))

def convolutionDigit (n m : ℕ) (a b : ℕ → ℕ) (k : ℕ) : ℕ :=
  ∑ ij ∈ ((Finset.range n).product (Finset.range m)).filter (fun ij => ij.1 + ij.2 = k),
    a ij.1 * b ij.2

theorem radixPack_mul_radixPack (base n m : ℕ) (a b : ℕ → ℕ) :
    radixPack base n a * radixPack base m b =
      radixPack base (n + m) (convolutionDigit n m a b) := by
  let S := (Finset.range n).product (Finset.range m)
  let G (ij : ℕ × ℕ) : ℕ := ij.1 + ij.2
  let F (ij : ℕ × ℕ) : ℕ := a ij.1 * b ij.2 * base ^ G ij
  have hm (i : ℕ × ℕ) (hi : i ∈ S) : G i ∈ Finset.range (n + m) := by
    obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp hi
    rw [Finset.mem_range] at h₁ h₂ ⊢
    dsimp [G]
    omega
  simp only [radixPack_eq_sum, Finset.sum_mul_sum]
  calc
    _ = ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range m, F (i, j) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      simp only [F, G, pow_add]
      ring
    _ = ∑ ij ∈ S, F ij := (Finset.sum_product (Finset.range n) (Finset.range m) F).symm
    _ = ∑ k ∈ Finset.range (n + m), ∑ ij ∈ S.filter (fun ij => G ij = k), F ij :=
      (Finset.sum_fiberwise_of_maps_to hm F).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      rw [convolutionDigit, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro ij hij
      have he := (Finset.mem_filter.mp hij).2
      dsimp only [F]
      rw [he]

theorem convolutionDigit_reverse_eq_dot (n : ℕ) (hn : 0 < n) (a b : ℕ → ℕ) :
    convolutionDigit n n a (fun j => b (n - 1 - j)) (n - 1) =
      ∑ i ∈ Finset.range n, a i * b i := by
  unfold convolutionDigit
  refine Finset.sum_bij (fun ij _ => ij.1) ?_ ?_ ?_ ?_
  · intro ij hij
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hij).1).1
  · intro ij hij kl hkl he
    have h₁ := (Finset.mem_filter.mp hij).2
    have h₂ := (Finset.mem_filter.mp hkl).2
    exact Prod.ext he (by omega)
  · intro i hi
    have hilt := Finset.mem_range.mp hi
    refine ⟨(i, n - 1 - i), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi, ?_⟩, ?_⟩, rfl⟩
    · exact Finset.mem_range.mpr (by omega)
    · change i + (n - 1 - i) = n - 1
      omega
  · intro ij hij
    have he := (Finset.mem_filter.mp hij).2
    change a ij.1 * b (n - 1 - ij.2) = a ij.1 * b ij.1
    rw [show n - 1 - ij.2 = ij.1 by omega]

theorem radixDigit_product_eq_dot (base n : ℕ) (a b : ℕ → ℕ)
    (hbase : 0 < base) (hn : 0 < n)
    (hcarry : ∀ k < n + n, convolutionDigit n n a (fun j => b (n - 1 - j)) k < base) :
    radixDigit base (n - 1) (radixPack base n a * radixPack base n (fun j => b (n - 1 - j))) =
      ∑ i ∈ Finset.range n, a i * b i := by
  rw [radixPack_mul_radixPack, radixDigit_radixPack _ _ _ _ hbase (by omega) hcarry,
    convolutionDigit_reverse_eq_dot n hn]

end PXPRevival


open Matrix
open scoped Classical Matrix.Norms.L2Operator

noncomputable section
namespace PXPRevival

variable {I J K M : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype M]

/-- The action of a rectangular matrix on a vector with its Euclidean norm. -/
def tensorAction (A : Matrix I J ℂ) (v : EuclideanSpace ℂ J) : EuclideanSpace ℂ I :=
  WithLp.toLp 2 (A.mulVec v)

omit [Fintype I] in
theorem tensorAction_mul (A : Matrix I J ℂ) (B : Matrix J K ℂ) (v : EuclideanSpace ℂ K) :
    tensorAction (A * B) v = tensorAction A (tensorAction B v) := by
  simp only [tensorAction, WithLp.ofLp_toLp, Matrix.mulVec_mulVec]

/-- Bounds on the squared norm after applying a matrix. -/
def TensorSqBounds (A : Matrix I J ℂ) (lo hi : ℝ) : Prop :=
  ∀ v : EuclideanSpace ℂ J, lo * ‖v‖ ^ 2 ≤ ‖tensorAction A v‖ ^ 2 ∧
    ‖tensorAction A v‖ ^ 2 ≤ hi * ‖v‖ ^ 2

theorem euclidean_norm_sq_reindex (e : I ≃ J) (v : J → ℂ) :
    ‖(WithLp.toLp 2 fun i => v (e i) : EuclideanSpace ℂ I)‖ ^ 2 =
      ‖(WithLp.toLp 2 v : EuclideanSpace ℂ J)‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq]
  exact e.sum_comp (fun j => ‖v j‖ ^ 2)

theorem TensorSqBounds.reindex_rows (e : K ≃ I) {A : Matrix I J ℂ} {lo hi : ℝ}
    (h : TensorSqBounds A lo hi) : TensorSqBounds (fun k j => A (e k) j) lo hi := by
  intro v
  have he : ‖tensorAction (fun k j => A (e k) j) v‖ ^ 2 = ‖tensorAction A v‖ ^ 2 :=
    euclidean_norm_sq_reindex e (tensorAction A v).ofLp
  rw [he]
  exact h v

theorem tensorSqBounds_one [DecidableEq I] : TensorSqBounds (1 : Matrix I I ℂ) 1 1 := by
  intro v
  simp [tensorAction]

theorem tensorSqBounds_of_gram [DecidableEq J] (Q : Matrix I J ℂ)
    (δ : ℝ) (hδ : ‖Qᴴ * Q - 1‖ ≤ δ) : TensorSqBounds Q (1 - δ) (1 + δ) :=
  fun v => approx_isometry_norm_sq_bounds Q v δ hδ

theorem TensorSqBounds.mul {A : Matrix I J ℂ} {B : Matrix J K ℂ}
    {a b c d : ℝ} (hA : TensorSqBounds A a b) (hB : TensorSqBounds B c d)
    (ha : 0 ≤ a) (hb : 0 ≤ b) : TensorSqBounds (A * B) (a * c) (b * d) := by
  intro v
  rw [tensorAction_mul]
  obtain ⟨hav, hbv⟩ := hA (tensorAction B v)
  obtain ⟨hcv, hdv⟩ := hB v
  constructor
  · rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hcv ha).trans hav
  · rw [mul_assoc]
    exact hbv.trans (mul_le_mul_of_nonneg_left hdv hb)

theorem TensorSqBounds.relax {A : Matrix I J ℂ} {a b c d : ℝ}
    (hA : TensorSqBounds A a b) (hac : c ≤ a) (hbd : b ≤ d) : TensorSqBounds A c d := by
  intro v
  obtain ⟨h₁, h₂⟩ := hA v
  exact ⟨(mul_le_mul_of_nonneg_right hac (sq_nonneg _)).trans h₁,
    h₂.trans (mul_le_mul_of_nonneg_right hbd (sq_nonneg _))⟩

theorem TensorSqBounds.opNorm_le [DecidableEq J] {A : Matrix I J ℂ} {lo hi : ℝ}
    (hA : TensorSqBounds A lo hi) (hhi : 0 ≤ hi) : ‖A‖ ≤ Real.sqrt hi := by
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro v
  change ‖tensorAction A v‖ ≤ Real.sqrt hi * ‖v‖
  apply le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  rw [mul_pow, Real.sq_sqrt hhi]
  exact (hA v).2

/-- Apply the same matrix to each slice indexed by an auxiliary coordinate. -/
def copyAlong {K : Type*} [DecidableEq K] (A : Matrix I J ℂ) :
    Matrix (I × K) (J × K) ℂ :=
  fun i j => if i.2 = j.2 then A i.1 j.1 else 0

omit [Fintype I] in
theorem copyAlong_apply [DecidableEq K] (A : Matrix I J ℂ) (v : EuclideanSpace ℂ (J × K))
    (i : I) (k : K) :
    tensorAction (copyAlong A) v (i, k) =
      tensorAction A (WithLp.toLp 2 fun j => v (j, k)) i := by
  simp [tensorAction, copyAlong, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, ite_mul]

private theorem norm_sq_eq_slice_sum (v : EuclideanSpace ℂ (I × K)) :
    ‖v‖ ^ 2 = ∑ k : K, ‖WithLp.toLp 2 (fun i : I => v (i, k))‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  exact Finset.sum_comm

theorem TensorSqBounds.copyAlong [DecidableEq K] {A : Matrix I J ℂ} {lo hi : ℝ}
    (hA : TensorSqBounds A lo hi) : TensorSqBounds (copyAlong (K := K) A) lo hi := by
  intro v
  let slice (k : K) : EuclideanSpace ℂ J := WithLp.toLp 2 fun j => v (j, k)
  have hv : ‖v‖ ^ 2 = ∑ k, ‖slice k‖ ^ 2 := norm_sq_eq_slice_sum v
  have hw : ‖tensorAction (PXPRevival.copyAlong A) v‖ ^ 2 =
      ∑ k : K, ‖tensorAction A (slice k)‖ ^ 2 := by
    rw [norm_sq_eq_slice_sum]
    apply Finset.sum_congr rfl
    intro k _
    congr 2
    ext i
    exact copyAlong_apply A v i k
  rw [hv, hw, Finset.mul_sum, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun k _ => (hA (slice k)).1,
    Finset.sum_le_sum fun k _ => (hA (slice k)).2⟩

theorem extend_canonical_environment [DecidableEq K] [DecidableEq M]
    {A : Matrix I J ℂ} {Q : Matrix (J × K) M ℂ} (n : ℕ)
    (hA : TensorSqBounds A ((1 - 1 / 131072 : ℝ) ^ n) ((1 + 1 / 131072 : ℝ) ^ n))
    (hQ : ‖Qᴴ * Q - 1‖ ≤ 1 / 131072) :
    TensorSqBounds (copyAlong (K := K) A * Q)
      ((1 - 1 / 131072 : ℝ) ^ (n + 1)) ((1 + 1 / 131072 : ℝ) ^ (n + 1)) := by
  rw [pow_succ, pow_succ]
  exact TensorSqBounds.mul hA.copyAlong (tensorSqBounds_of_gram Q _ hQ)
    (pow_nonneg (by norm_num) _) (pow_nonneg (by norm_num) _)

theorem canonical_environment_norm_bounds {A : Matrix I J ℂ} {n : ℕ} (hn : n ≤ 73)
    (hA : TensorSqBounds A ((1 - 1 / 131072 : ℝ) ^ n) ((1 + 1 / 131072 : ℝ) ^ n)) :
    TensorSqBounds A ((99 / 100 : ℝ) ^ 2) ((101 / 100 : ℝ) ^ 2) := by
  obtain ⟨h₁, h₂⟩ := canonical_environment_error_product hn
  exact hA.relax h₁ h₂

theorem canonical_environment_opNorm_le [DecidableEq J] {A : Matrix I J ℂ} {n : ℕ}
    (hn : n ≤ 73)
    (hA : TensorSqBounds A ((1 - 1 / 131072 : ℝ) ^ n) ((1 + 1 / 131072 : ℝ) ^ n)) :
    ‖A‖ ≤ 1001 / 1000 := by
  have hhi : (1 + 1 / 131072 : ℝ) ^ n ≤ (1001 / 1000 : ℝ) ^ 2 := by
    calc
      _ ≤ (1 + 1 / 131072 : ℝ) ^ 73 := pow_le_pow_right₀ (by norm_num) hn
      _ ≤ _ := by norm_num
  refine ((hA.relax le_rfl hhi).opNorm_le (sq_nonneg _)).trans_eq ?_
  exact Real.sqrt_sq (by norm_num)

theorem TensorSqBounds.frobeniusSq_mul_ge_left {A : Matrix I J ℂ} {lo hi : ℝ}
    (hA : TensorSqBounds A lo hi) (E : Matrix J K ℂ) :
    lo * frobeniusSq E ≤ frobeniusSq (A * E) := by
  have hcol (k : K) : lo * (∑ j, ‖E j k‖ ^ 2) ≤ ∑ i, ‖(A * E) i k‖ ^ 2 := by
    let v := WithLp.toLp 2 (E.col k)
    have h := (hA v).1
    simpa only [tensorAction, v, EuclideanSpace.norm_sq_eq, Matrix.mulVec, dotProduct,
      Matrix.col, Matrix.transpose_apply, WithLp.ofLp_toLp, Matrix.mul_apply] using h
  unfold frobeniusSq
  rw [Finset.sum_comm (s := (Finset.univ : Finset J)), Finset.mul_sum, Finset.sum_comm]
  exact Finset.sum_le_sum fun k _ => hcol k

theorem TensorSqBounds.frobeniusSq_mul_ge_right {B : Matrix J K ℂ} {lo hi : ℝ}
    (hB : TensorSqBounds Bᴴ lo hi) (E : Matrix I J ℂ) :
    lo * frobeniusSq E ≤ frobeniusSq (E * B) := by
  have h := hB.frobeniusSq_mul_ge_left Eᴴ
  rw [frobeniusSq_conjTranspose, ← Matrix.conjTranspose_mul, frobeniusSq_conjTranspose] at h
  exact h

theorem frobeniusSq_sandwich_lower_bound {A : Matrix I J ℂ} {B : Matrix K M ℂ}
    {lo₁ hi₁ lo₂ hi₂ : ℝ} (hA : TensorSqBounds A lo₁ hi₁) (hB : TensorSqBounds Bᴴ lo₂ hi₂)
    (hlo₂ : 0 ≤ lo₂) (E : Matrix J K ℂ) :
    (lo₂ * lo₁) * frobeniusSq E ≤ frobeniusSq (A * E * B) := by
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (hA.frobeniusSq_mul_ge_left E) hlo₂).trans
    (hB.frobeniusSq_mul_ge_right (A * E))

variable {P : Type*} [Fintype P]

/-- Contract a physical block between the tensors for its left and right environments. -/
def localBlockState (A : Matrix I J ℂ) (B : Matrix K M ℂ) (C : P → Matrix J K ℂ) :
    EuclideanSpace ℂ ((I × P) × M) :=
  WithLp.toLp 2 fun i => (A * C i.1.2 * B) i.1.1 i.2

theorem localBlockState_norm_sq (A : Matrix I J ℂ) (B : Matrix K M ℂ)
    (C : P → Matrix J K ℂ) :
    ‖localBlockState A B C‖ ^ 2 = ∑ p, frobeniusSq (A * C p * B) := by
  simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  change (∑ i : I, ∑ p : P, ∑ m : M, ‖(A * C p * B) i m‖ ^ 2) = _
  rw [Finset.sum_comm]
  rfl

omit [Fintype I] [Fintype M] [Fintype P] in
theorem localBlockState_sub (A : Matrix I J ℂ) (B : Matrix K M ℂ)
    (C D : P → Matrix J K ℂ) :
    localBlockState A B (fun p => C p - D p) = localBlockState A B C - localBlockState A B D := by
  rw [WithLp.ext_iff]
  funext i
  change (A * (C i.1.2 - D i.1.2) * B) i.1.1 i.2 =
    (A * C i.1.2 * B) i.1.1 i.2 - (A * D i.1.2 * B) i.1.1 i.2
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply]

theorem localBlockState_error_bound [DecidableEq J] [DecidableEq K] [DecidableEq M]
    (A : Matrix I J ℂ) (B : Matrix K M ℂ) (C D : P → Matrix J K ℂ) :
    ‖localBlockState A B C - localBlockState A B D‖ ^ 2 ≤
      (‖A‖ * ‖B‖) ^ 2 * ∑ p, frobeniusSq (C p - D p) := by
  rw [← localBlockState_sub, localBlockState_norm_sq, Finset.mul_sum]
  exact Finset.sum_le_sum fun p _ => frobeniusSq_sandwich_bound A (C p - D p) B

theorem localBlockState_norm_sq_lower {A : Matrix I J ℂ} {B : Matrix K M ℂ}
    {lo₁ hi₁ lo₂ hi₂ : ℝ} (hA : TensorSqBounds A lo₁ hi₁) (hB : TensorSqBounds Bᴴ lo₂ hi₂)
    (hlo₂ : 0 ≤ lo₂) (C : P → Matrix J K ℂ) :
    (lo₂ * lo₁) * (∑ p, frobeniusSq (C p)) ≤ ‖localBlockState A B C‖ ^ 2 := by
  rw [localBlockState_norm_sq, Finset.mul_sum]
  exact Finset.sum_le_sum fun p _ => frobeniusSq_sandwich_lower_bound hA hB hlo₂ (C p)

omit [Fintype I] [Fintype M] [Fintype P] in
theorem localBlockState_project [DecidableEq P] (A : Matrix I J ℂ) (B : Matrix K M ℂ)
    (C : P → Matrix J K ℂ) (p : P) :
    localBlockState A B (fun k => if k = p then C k else 0) =
      WithLp.toLp 2 (fun i => if i.1.2 = p then localBlockState A B C i else 0) := by
  rw [WithLp.ext_iff]
  funext i
  change (A * (if i.1.2 = p then C i.1.2 else 0) * B) i.1.1 i.2 =
    if i.1.2 = p then (A * C i.1.2 * B) i.1.1 i.2 else 0
  split_ifs <;> simp

theorem localBlockState_project_norm_sq [DecidableEq P] (A : Matrix I J ℂ) (B : Matrix K M ℂ)
    (C : P → Matrix J K ℂ) (p : P) :
    ‖WithLp.toLp 2 (fun i => if i.1.2 = p then localBlockState A B C i else 0)‖ ^ 2 =
      frobeniusSq (A * C p * B) := by
  rw [← localBlockState_project, localBlockState_norm_sq]
  calc
    _ = ∑ k : P, if k = p then frobeniusSq (A * C k * B) else 0 := by
      apply Finset.sum_congr rfl
      intro k _
      split_ifs <;> simp [frobeniusSq]
    _ = _ := by simp

theorem canonical_environment_joint_bounds [DecidableEq J] [DecidableEq K] [DecidableEq M]
    {A : Matrix I J ℂ} {B : Matrix K M ℂ} {n m : ℕ} (hnm : n + m ≤ 73)
    (hA : TensorSqBounds A ((1 - 1 / 131072 : ℝ) ^ n) ((1 + 1 / 131072 : ℝ) ^ n))
    (hB : TensorSqBounds Bᴴ ((1 - 1 / 131072 : ℝ) ^ m) ((1 + 1 / 131072 : ℝ) ^ m)) :
    ‖A‖ * ‖B‖ ≤ 101 / 100 ∧
      ∀ E : Matrix J K ℂ, (99 / 100 : ℝ) ^ 2 * frobeniusSq E ≤ frobeniusSq (A * E * B) := by
  obtain ⟨hlo, hhi⟩ := canonical_environment_error_product hnm
  have hp (k : ℕ) : 0 ≤ (1 + 1 / 131072 : ℝ) ^ k := pow_nonneg (by norm_num) _
  have ha := pow_le_pow_left₀ (norm_nonneg A) (hA.opNorm_le (hp n)) 2
  have hb := pow_le_pow_left₀ (norm_nonneg Bᴴ) (hB.opNorm_le (hp m)) 2
  rw [Real.sq_sqrt (hp n)] at ha
  rw [Matrix.l2_opNorm_conjTranspose, Real.sq_sqrt (hp m)] at hb
  constructor
  · apply le_of_pow_le_pow_left₀ two_ne_zero (by norm_num)
    rw [mul_pow]
    exact (mul_le_mul ha hb (sq_nonneg _) (hp n)).trans ((pow_add _ n m).ge.trans hhi)
  · intro E
    have he : 0 ≤ frobeniusSq E := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
    have hE := frobeniusSq_sandwich_lower_bound hA hB (pow_nonneg (by norm_num) _) E
    rw [← pow_add, add_comm m n] at hE
    exact (mul_le_mul_of_nonneg_right hlo he).trans hE

end PXPRevival


namespace PXPRevival

theorem radixPack_lt_pow (base n : ℕ) (a : ℕ → ℕ)
    (ha : ∀ i < n, a i < base) : radixPack base n a < base ^ n := by
  induction n generalizing a with
  | zero => simp [radixPack]
  | succ n ih =>
    have htail := ih (fun i => a (i + 1)) (fun i hi => ha _ (by omega))
    rw [radixPack, pow_succ']
    calc
      _ < base + base * radixPack base n (fun i => a (i + 1)) :=
        Nat.add_lt_add_right (ha 0 (by omega)) _
      _ = base * (radixPack base n (fun i => a (i + 1)) + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left base (by omega)

theorem radixPack_sum {ι : Type*} (base n : ℕ) (s : Finset ι) (a : ι → ℕ → ℕ) :
    radixPack base n (fun i => ∑ t ∈ s, a t i) = ∑ t ∈ s, radixPack base n (a t) := by
  simp only [radixPack_eq_sum, Finset.sum_mul]
  exact Finset.sum_comm

/-- Store a rectangular array in column order, with one radix slot per entry. -/
def radixRectangle (base rows cols : ℕ) (a : ℕ → ℕ → ℕ) : ℕ :=
  radixPack (base ^ rows) cols fun j => radixPack base rows fun i => a i j

theorem radixRectangle_lt_pow (base rows cols : ℕ) (a : ℕ → ℕ → ℕ)
    (ha : ∀ i < rows, ∀ j < cols, a i j < base) :
    radixRectangle base rows cols a < (base ^ rows) ^ cols := by
  exact radixPack_lt_pow _ _ _ fun j hj => radixPack_lt_pow _ _ _ fun i hi => ha i hi j hj

theorem radixRectangle_entry (base rows cols i j : ℕ) (a : ℕ → ℕ → ℕ)
    (hbase : 0 < base) (hi : i < rows) (hj : j < cols)
    (ha : ∀ i < rows, ∀ j < cols, a i j < base) :
    radixDigit base i (radixDigit (base ^ rows) j (radixRectangle base rows cols a)) = a i j := by
  unfold radixRectangle
  rw [radixDigit_radixPack _ _ _ _ (pow_pos hbase _) hj
    (fun k hk => radixPack_lt_pow _ _ _ (fun l hl => ha l hl k hk))]
  exact radixDigit_radixPack _ _ _ _ hbase hi fun k hk => ha k hk j hj

theorem radixRectangle_outer (base rows cols : ℕ) (a b : ℕ → ℕ) :
    radixRectangle base rows cols (fun i j => a i * b j) =
      radixPack base rows a * radixPack (base ^ rows) cols b := by
  simp only [radixRectangle, radixPack_eq_sum, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem radixRectangle_sum {ι : Type*} (base rows cols : ℕ) (s : Finset ι)
    (a : ι → ℕ → ℕ → ℕ) :
    radixRectangle base rows cols (fun i j => ∑ t ∈ s, a t i j) =
      ∑ t ∈ s, radixRectangle base rows cols (a t) := by
  simp only [radixRectangle, radixPack_sum]

private def rectanglePairs (depth q : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range depth).product (Finset.range depth)).filter (fun kl => kl.1 + kl.2 = q)

private theorem card_rectanglePairs_le (depth q : ℕ) : (rectanglePairs depth q).card ≤ depth := by
  calc
    _ ≤ (Finset.range depth).card := ?_
    _ = depth := Finset.card_range _
  refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
  · intro kl hkl
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hkl).1).1
  · intro kl hkl ks hks h
    have hkl' := (Finset.mem_filter.mp hkl).2
    have hks' := (Finset.mem_filter.mp hks).2
    exact Prod.ext h (by omega)

/-- Extract the middle rectangular block of a packed multiplication. -/
def radixRectangleProduct (base rows cols depth : ℕ) (A B : ℕ → ℕ → ℕ) : ℕ :=
  let stride := (base ^ rows) ^ cols
  let left := radixPack stride depth fun k => radixPack base rows fun i => A i k
  let right := radixPack stride depth fun k =>
    radixPack (base ^ rows) cols fun j => B (depth - 1 - k) j
  radixDigit stride (depth - 1) (left * right)

/-- Multiplication contracts the depth index in the middle block. The outer radix
is large enough to contain an entire rectangular coefficient without carries. -/
theorem radixRectangle_middle_product (base rows cols depth maxA maxB : ℕ)
    (A B : ℕ → ℕ → ℕ) (hbase : 0 < base) (hd : 0 < depth)
    (hA : ∀ i k, A i k ≤ maxA) (hB : ∀ k j, B k j ≤ maxB)
    (hcarry : depth * (maxA * maxB) < base) :
    radixRectangleProduct base rows cols depth A B =
      radixRectangle base rows cols (fun i j => ∑ k ∈ Finset.range depth, A i k * B k j) := by
  let a (k : ℕ) := radixPack base rows fun i => A i k
  let b (k : ℕ) := radixPack (base ^ rows) cols fun j => B (depth - 1 - k) j
  let c (q i j : ℕ) := ∑ kl ∈ rectanglePairs depth q, A i kl.1 * B (depth - 1 - kl.2) j
  have hc (q : ℕ) : convolutionDigit depth depth a b q = radixRectangle base rows cols (c q) := by
    simp only [c, radixRectangle_sum]
    unfold convolutionDigit rectanglePairs
    apply Finset.sum_congr rfl
    intro kl _
    exact (radixRectangle_outer _ _ _ (fun i => A i kl.1) (fun j => B (depth - 1 - kl.2) j)).symm
  have hb (q i j : ℕ) : c q i j < base := by
    calc
      _ ≤ ∑ _ ∈ rectanglePairs depth q, maxA * maxB :=
        Finset.sum_le_sum fun kl _ => Nat.mul_le_mul (hA i kl.1) (hB (depth - 1 - kl.2) j)
      _ = (rectanglePairs depth q).card * (maxA * maxB) := by simp
      _ ≤ depth * (maxA * maxB) := Nat.mul_le_mul_right _ (card_rectanglePairs_le depth q)
      _ < base := hcarry
  change radixDigit _ _ (radixPack _ depth a * radixPack _ depth b) = _
  rw [radixPack_mul_radixPack, radixDigit_radixPack _ _ _ _ (pow_pos (pow_pos hbase _) _) (by omega)
    (fun q _ => (hc q).trans_lt (radixRectangle_lt_pow _ _ _ _ (fun i _ j _ => hb q i j))), hc]
  congr 1
  funext i j
  exact convolutionDigit_reverse_eq_dot depth hd (A i) (fun k => B k j)

/-- Encode signed entries using a nonnegative translation before packing. -/
def shiftedEntry (shift entry : ℤ) : ℕ := (entry + shift).toNat

theorem shifted_dot_recover (n : ℕ) (left right : ℕ → ℤ) (s t : ℤ)
    (hl : ∀ k < n, 0 ≤ left k + s) (hr : ∀ k < n, 0 ≤ right k + t) :
    ((∑ k ∈ Finset.range n, shiftedEntry s (left k) * shiftedEntry t (right k) : ℕ) : ℤ) -
      t * (∑ k ∈ Finset.range n, left k) - s * (∑ k ∈ Finset.range n, right k) - n * s * t =
      ∑ k ∈ Finset.range n, left k * right k := by
  have h : ((∑ k ∈ Finset.range n, shiftedEntry s (left k) * shiftedEntry t (right k) : ℕ) : ℤ) =
      ∑ k ∈ Finset.range n, (left k + s) * (right k + t) := by
    push_cast
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [shiftedEntry, shiftedEntry, Int.toNat_of_nonneg (hl k (Finset.mem_range.mp hk)),
      Int.toNat_of_nonneg (hr k (Finset.mem_range.mp hk))]
  rw [h]
  simp only [add_mul, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

theorem radixRectangle_signed_entry (base rows cols depth maxA maxB i j : ℕ)
    (A B : ℕ → ℕ → ℤ) (s t : ℤ) (hbase : 0 < base) (hd : 0 < depth)
    (hi : i < rows) (hj : j < cols)
    (hleft : ∀ k < depth, 0 ≤ A i k + s) (hright : ∀ k < depth, 0 ≤ B k j + t)
    (hA : ∀ i k, shiftedEntry s (A i k) ≤ maxA)
    (hB : ∀ k j, shiftedEntry t (B k j) ≤ maxB) (hcarry : depth * (maxA * maxB) < base) :
    let payload := radixRectangleProduct base rows cols depth
      (fun i k => shiftedEntry s (A i k)) (fun k j => shiftedEntry t (B k j))
    (radixDigit base i (radixDigit (base ^ rows) j payload) : ℤ) -
      t * (∑ k ∈ Finset.range depth, A i k) - s * (∑ k ∈ Finset.range depth, B k j) -
      depth * s * t = ∑ k ∈ Finset.range depth, A i k * B k j := by
  dsimp only
  rw [radixRectangle_middle_product base rows cols depth maxA maxB _ _ hbase hd hA hB hcarry,
    radixRectangle_entry _ _ _ _ _ _ hbase hi hj]
  · exact shifted_dot_recover depth (A i) (fun k => B k j) s t hleft hright
  · intro i _ j _
    calc
      _ ≤ ∑ _ ∈ Finset.range depth, maxA * maxB :=
        Finset.sum_le_sum fun k _ => Nat.mul_le_mul (hA i k) (hB k j)
      _ = depth * (maxA * maxB) := by simp
      _ < base := hcarry

end PXPRevival


open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section
namespace PXPRevival

variable {I J K 𝕜 : Type*} [Fintype I] [Fintype J] [Fintype K]

def frobeniusNorm [Norm 𝕜] (A : Matrix I J 𝕜) : ℝ := Real.sqrt (frobeniusSq A)

private def matrixVector [RCLike 𝕜] (A : Matrix I J 𝕜) : EuclideanSpace 𝕜 (I × J) :=
  WithLp.toLp 2 (fun ij => A ij.1 ij.2)

private theorem frobeniusNorm_eq_norm_matrixVector [RCLike 𝕜] (A : Matrix I J 𝕜) :
    frobeniusNorm A = ‖matrixVector A‖ := by
  rw [frobeniusNorm, ← Real.sqrt_sq (norm_nonneg (matrixVector A)), EuclideanSpace.norm_sq_eq,
    Fintype.sum_prod_type]
  rfl

theorem frobeniusNorm_sub_triangle [RCLike 𝕜] (A B C : Matrix I J 𝕜) :
    frobeniusNorm (A - C) ≤ frobeniusNorm (A - B) + frobeniusNorm (B - C) := by
  simp only [frobeniusNorm_eq_norm_matrixVector]
  change ‖matrixVector A - matrixVector C‖ ≤
    ‖matrixVector A - matrixVector B‖ + ‖matrixVector B - matrixVector C‖
  calc
    _ = ‖(matrixVector A - matrixVector B) + (matrixVector B - matrixVector C)‖ := by
      rw [sub_add_sub_cancel]
    _ ≤ _ := norm_add_le _ _

theorem frobeniusNorm_sub_comm [RCLike 𝕜] (A B : Matrix I J 𝕜) :
    frobeniusNorm (A - B) = frobeniusNorm (B - A) := by
  simp only [frobeniusNorm_eq_norm_matrixVector]
  change ‖matrixVector A - matrixVector B‖ = ‖matrixVector B - matrixVector A‖
  exact norm_sub_rev _ _

omit [Fintype I] [Fintype J] in
theorem unscaleMatrix_sub (A B : Matrix I J ℤ) :
    unscaleMatrix (A - B) = unscaleMatrix A - unscaleMatrix B := by
  ext i j
  simp [unscaleMatrix, Matrix.sub_apply, Int.cast_sub, sub_div]

/-- Check the Frobenius norm from the sum of squared integer entries. -/
theorem frobeniusNorm_unscale_le (E : Matrix I J ℤ) (e : ℕ)
    (he : ∑ i, ∑ j, E i j ^ 2 ≤ (e : ℤ) ^ 2) :
    frobeniusNorm (unscaleMatrix E) ≤ (e : ℝ) / (dyadicScale : ℝ) := by
  have hcast : ∑ i, ∑ j, (E i j : ℝ) ^ 2 ≤ (e : ℝ) ^ 2 := by exact_mod_cast he
  have hnonneg : 0 ≤ (e : ℝ) / (dyadicScale : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) (by norm_num [dyadicScale])
  apply (Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq hnonneg)
  simp only [frobeniusSq, unscaleMatrix, Matrix.map_apply, Real.norm_eq_abs, sq_abs, div_pow,
    ← Finset.sum_div]
  exact div_le_div_of_nonneg_right hcast (sq_nonneg _)

theorem frobeniusNorm_rounded_product_le (A : Matrix I J ℤ) (B : Matrix J K ℤ) (r : ℕ)
    (hr : Fintype.card I * Fintype.card K ≤ (2 * r) ^ 2) :
    frobeniusNorm (unscaleMatrix (roundedMatrixProduct A B) - unscaleMatrix A * unscaleMatrix B) ≤
      (r : ℝ) / (dyadicScale : ℝ) := by
  have hdim : (Fintype.card I : ℝ) * (Fintype.card K : ℝ) ≤ (2 * (r : ℝ)) ^ 2 := by
    exact_mod_cast hr
  have hd : 0 < (dyadicScale : ℝ) := by norm_num [dyadicScale]
  have hnonneg : 0 ≤ (r : ℝ) / (dyadicScale : ℝ) := div_nonneg (Nat.cast_nonneg _) hd.le
  apply (Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq hnonneg)
  simp only [frobeniusSq, Real.norm_eq_abs, sq_abs]
  calc
    _ ≤ (Fintype.card I : ℝ) * (Fintype.card K : ℝ) * (1 / (2 * (dyadicScale : ℝ))) ^ 2 :=
      rounded_product_squared_frobenius_error A B
    _ ≤ (2 * (r : ℝ)) ^ 2 * (1 / (2 * (dyadicScale : ℝ))) ^ 2 :=
      mul_le_mul_of_nonneg_right hdim (sq_nonneg _)
    _ = _ := by field_simp

/-- Turn the checked integer residual and dimension allowance into the bound used
for both the factorization residual and its Gram matrix. -/
theorem frobeniusNorm_dyadic_residual (A : Matrix I J ℤ) (B : Matrix J K ℤ)
    (target : Matrix I K ℤ) (e r : ℕ)
    (he : ∑ i, ∑ k, ((roundedMatrixProduct A B - target) i k) ^ 2 ≤ (e : ℤ) ^ 2)
    (hr : Fintype.card I * Fintype.card K ≤ (2 * r) ^ 2) :
    frobeniusNorm (unscaleMatrix A * unscaleMatrix B - unscaleMatrix target) ≤
      ((e : ℝ) + r) / (dyadicScale : ℝ) := by
  let P := unscaleMatrix (roundedMatrixProduct A B)
  have h₁ := frobeniusNorm_rounded_product_le A B r hr
  have h₂ := frobeniusNorm_unscale_le _ e he
  rw [unscaleMatrix_sub] at h₂
  have h₃ := frobeniusNorm_sub_triangle (unscaleMatrix A * unscaleMatrix B) P (unscaleMatrix target)
  rw [frobeniusNorm_sub_comm (unscaleMatrix A * unscaleMatrix B) P] at h₃
  exact h₃.trans ((add_le_add h₁ h₂).trans_eq (by rw [← add_div, add_comm]))

theorem dyadic_gram_frobenius_le [DecidableEq J] (Q : Matrix I J ℤ) (e r : ℕ)
    (he : ∑ i, ∑ j, ((roundedMatrixProduct Qᵀ Q - Matrix.diagonal (fun _ : J => dyadicScale)) i j) ^ 2 ≤
      (e : ℤ) ^ 2) (hr : Fintype.card J * Fintype.card J ≤ (2 * r) ^ 2) :
    frobeniusNorm ((unscaleMatrix Q)ᵀ * unscaleMatrix Q - 1) ≤ ((e : ℝ) + r) / (dyadicScale : ℝ) := by
  let Idyadic := Matrix.diagonal (fun _ : J => dyadicScale)
  have hs : unscaleMatrix Idyadic = (1 : Matrix J J ℝ) := by
    ext i j
    by_cases hij : i = j <;>
      simp [Idyadic, unscaleMatrix, Matrix.one_apply, hij, dyadicScale]
  have ht : unscaleMatrix Qᵀ = (unscaleMatrix Q)ᵀ := rfl
  have h := frobeniusNorm_dyadic_residual Qᵀ Q Idyadic e r he hr
  rw [ht, hs] at h
  exact h

theorem dyadic_gram_opNorm_le [DecidableEq J] (Q : Matrix I J ℤ) (e r : ℕ)
    (he : ∑ i, ∑ j, ((roundedMatrixProduct Qᵀ Q - Matrix.diagonal (fun _ : J => dyadicScale)) i j) ^ 2 ≤
      (e : ℤ) ^ 2) (hr : Fintype.card J * Fintype.card J ≤ (2 * r) ^ 2) :
    ‖(unscaleMatrix Q)ᵀ * unscaleMatrix Q - 1‖ ≤ ((e : ℝ) + r) / (dyadicScale : ℝ) :=
  (l2_opNorm_le_sqrt_entrySquares _).trans (dyadic_gram_frobenius_le Q e r he hr)

def complexMatrix (A : Matrix I J ℝ) : Matrix I J ℂ := A.map Complex.ofReal

omit [Fintype I] [Fintype K] in
theorem complexMatrix_mul (A : Matrix I J ℝ) (B : Matrix J K ℝ) :
    complexMatrix (A * B) = complexMatrix A * complexMatrix B := by
  ext i k
  simp only [complexMatrix, Matrix.map_apply, Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]

omit [Fintype I] [Fintype J] in
theorem complexMatrix_sub (A B : Matrix I J ℝ) :
    complexMatrix (A - B) = complexMatrix A - complexMatrix B := by
  ext i j
  simp [complexMatrix, Matrix.sub_apply]

omit [Fintype I] [Fintype J] in
theorem complexMatrix_adjoint (A : Matrix I J ℝ) : (complexMatrix A)ᴴ = complexMatrix Aᵀ := by
  ext i j
  simp [complexMatrix, Matrix.conjTranspose_apply]

omit [Fintype I] [Fintype J] in
theorem complexMatrix_one [DecidableEq I] : complexMatrix (1 : Matrix I I ℝ) = (1 : Matrix I I ℂ) := by
  ext i j
  by_cases h : i = j <;> simp [complexMatrix, Matrix.one_apply, h]

theorem frobeniusSq_complexMatrix (A : Matrix I J ℝ) : frobeniusSq (complexMatrix A) = frobeniusSq A := by
  simp only [frobeniusSq, complexMatrix, Matrix.map_apply, Complex.norm_real]

omit [Fintype I] [Fintype J] in
def dyadicMatrix (A : Matrix I J ℤ) : Matrix I J ℂ := complexMatrix (unscaleMatrix A)

theorem dyadic_complex_residual_le (A : Matrix I J ℤ) (B : Matrix J K ℤ)
    (target : Matrix I K ℤ) (e r : ℕ)
    (he : ∑ i, ∑ k, ((roundedMatrixProduct A B - target) i k) ^ 2 ≤ (e : ℤ) ^ 2)
    (hr : Fintype.card I * Fintype.card K ≤ (2 * r) ^ 2) :
    frobeniusNorm (dyadicMatrix A * dyadicMatrix B - dyadicMatrix target) ≤
      ((e : ℝ) + r) / (dyadicScale : ℝ) := by
  rw [dyadicMatrix, dyadicMatrix, dyadicMatrix, ← complexMatrix_mul, ← complexMatrix_sub,
    frobeniusNorm, frobeniusSq_complexMatrix]
  exact frobeniusNorm_dyadic_residual A B target e r he hr

/-- The integer Gram check applies to the complex matrices of the configuration
basis, with the same Frobenius bound as for their real entries. -/
theorem dyadic_complex_gram_opNorm_le [DecidableEq J] (Q : Matrix I J ℤ) (e r : ℕ)
    (he : ∑ i, ∑ j, ((roundedMatrixProduct Qᵀ Q - Matrix.diagonal (fun _ : J => dyadicScale)) i j) ^ 2 ≤
      (e : ℤ) ^ 2) (hr : Fintype.card J * Fintype.card J ≤ (2 * r) ^ 2) :
    ‖(complexMatrix (unscaleMatrix Q))ᴴ * complexMatrix (unscaleMatrix Q) - 1‖ ≤
      ((e : ℝ) + r) / (dyadicScale : ℝ) := by
  rw [complexMatrix_adjoint, ← complexMatrix_mul, ← complexMatrix_one, ← complexMatrix_sub]
  refine (l2_opNorm_le_sqrt_entrySquares _).trans ?_
  change Real.sqrt (frobeniusSq (complexMatrix _)) ≤ _
  rw [frobeniusSq_complexMatrix]
  exact dyadic_gram_frobenius_le Q e r he hr

theorem dyadic_complex_frobeniusSq_lower (A : Matrix I J ℤ) (q : ℕ)
    (hq : (q : ℤ) ^ 2 ≤ ∑ i, ∑ j, (A i j) ^ 2) :
    ((q : ℝ) / (dyadicScale : ℝ)) ^ 2 ≤ frobeniusSq (complexMatrix (unscaleMatrix A)) := by
  have hq' : (q : ℝ) ^ 2 ≤ ∑ i, ∑ j, (A i j : ℝ) ^ 2 := by exact_mod_cast hq
  rw [frobeniusSq_complexMatrix, frobeniusSq, div_pow]
  simp only [unscaleMatrix, Matrix.map_apply, Real.norm_eq_abs, sq_abs, div_pow, ← Finset.sum_div]
  exact div_le_div_of_nonneg_right hq' (sq_nonneg _)

theorem frobeniusNorm_mul_le_left [RCLike 𝕜] [DecidableEq J] [DecidableEq K]
    (A : Matrix I J 𝕜) (B : Matrix J K 𝕜) :
    frobeniusNorm (A * B) ≤ ‖A‖ * frobeniusNorm B := by
  calc
    _ ≤ Real.sqrt (‖A‖ ^ 2 * frobeniusSq B) := Real.sqrt_le_sqrt (frobeniusSq_mul_le_left A B)
    _ = _ := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg A)]; rfl

theorem frobeniusNorm_mul_le_right [RCLike 𝕜] [DecidableEq I] [DecidableEq J] [DecidableEq K]
    (A : Matrix I J 𝕜) (B : Matrix J K 𝕜) :
    frobeniusNorm (A * B) ≤ frobeniusNorm A * ‖B‖ := by
  calc
    _ ≤ Real.sqrt (frobeniusSq A * ‖B‖ ^ 2) := Real.sqrt_le_sqrt (frobeniusSq_mul_le_right A B)
    _ = _ := by rw [mul_comm, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg B), mul_comm]; rfl

/-- Bound the change in a two-tensor contraction when factoring the first
tensor and absorbing the transfer into the second tensor. -/
theorem frobeniusNorm_absorb_error {M : Type*} [Fintype M] [RCLike 𝕜]
    [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq M]
    (A : Matrix I J 𝕜) (B : Matrix J K 𝕜) (Q : Matrix I M 𝕜) (R : Matrix M J 𝕜) (T : Matrix M K 𝕜) :
    frobeniusNorm (A * B - Q * T) ≤
      frobeniusNorm (A - Q * R) * ‖B‖ + ‖Q‖ * frobeniusNorm (R * B - T) := by
  calc
    _ ≤ frobeniusNorm (A * B - (Q * R * B)) + frobeniusNorm (Q * R * B - Q * T) :=
      frobeniusNorm_sub_triangle _ _ _
    _ = frobeniusNorm ((A - Q * R) * B) + frobeniusNorm (Q * (R * B - T)) := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc Q R B]
    _ ≤ _ := add_le_add (frobeniusNorm_mul_le_right _ _) (frobeniusNorm_mul_le_left _ _)

end PXPRevival


open Matrix PXPRevival
open scoped Classical Matrix.Norms.L2Operator

noncomputable section
namespace PXP

variable {L : ℕ}

private theorem vacancy_action (j : Site L) (v : EuclideanSpace ℂ (Configuration L))
    (x : Configuration L) : tensorAction (siteVacancy j) v x = if x j = false then v x else 0 := by
  simp [tensorAction, siteVacancy, Matrix.mulVec, dotProduct, Matrix.diagonal_apply, ite_mul]

private theorem occupied_action (j : Site L) (v : EuclideanSpace ℂ (Configuration L))
    (x : Configuration L) : tensorAction (1 - siteVacancy j) v x = if x j = false then 0 else v x := by
  change ((1 - siteVacancy j).mulVec v) x = _
  rw [Matrix.sub_mulVec, Matrix.one_mulVec]
  change v x - tensorAction (siteVacancy j) v x = _
  rw [vacancy_action]
  split <;> simp

private theorem vacancy_split_sq (j : Site L) (v : EuclideanSpace ℂ (Configuration L)) :
    ‖tensorAction (siteVacancy j) v‖ ^ 2 + ‖tensorAction (1 - siteVacancy j) v‖ ^ 2 = ‖v‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rw [vacancy_action, occupied_action]
  split <;> simp

private theorem vacancy_disjoint_sq (j : Site L) (u v : EuclideanSpace ℂ (Configuration L)) :
    ‖tensorAction (1 - siteVacancy j) u - tensorAction (siteVacancy j) v‖ ^ 2 =
      ‖tensorAction (1 - siteVacancy j) u‖ ^ 2 + ‖tensorAction (siteVacancy j) v‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  change ‖tensorAction (1 - siteVacancy j) u x - tensorAction (siteVacancy j) v x‖ ^ 2 = _
  rw [occupied_action, vacancy_action]
  split <;> simp

private theorem tensorAction_sub' (A B : FullMatrix L) (v : EuclideanSpace ℂ (Configuration L)) :
    tensorAction (A - B) v = tensorAction A v - tensorAction B v := by
  rw [WithLp.ext_iff]
  change (A - B).mulVec v = A.mulVec v - B.mulVec v
  exact Matrix.sub_mulVec _ _ _

/-- A term that flips the boundary bit takes a difference supported on the
vacant sector to two orthogonal blocks of its commutator. -/
theorem vacancy_supported_commutator_le (j : Site L) (X D : FullMatrix L)
    (hX : ‖X‖ ≤ 1) (hflip : X * siteVacancy j = (1 - siteVacancy j) * X)
    (hleft : siteVacancy j * D = D) (hright : D * siteVacancy j = D) :
    ‖operatorCommutator X D‖ ≤ ‖D‖ := by
  let P := siteVacancy j
  let Q : FullMatrix L := 1 - P
  change X * P = Q * X at hflip
  change P * D = D at hleft
  change D * P = D at hright
  have hflip' : P * X = X * Q := by
    show P * X = X * (1 - P)
    rw [mul_sub, mul_one, hflip]
    simp [Q, sub_mul]
  have hXDleft : Q * (X * D) = X * D := by
    rw [← mul_assoc, ← hflip, mul_assoc, hleft]
  have hXDright : (X * D) * P = X * D := by rw [mul_assoc, hright]
  have hDXleft : P * (D * X) = D * X := by rw [← mul_assoc, hleft]
  have hDXright : (D * X) * Q = D * X := by rw [mul_assoc, ← hflip', ← mul_assoc, hright]
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg D)
  intro v
  change ‖tensorAction (operatorCommutator X D) v‖ ≤ ‖D‖ * ‖v‖
  have haction (A : FullMatrix L) (u : EuclideanSpace ℂ (Configuration L)) :
      ‖tensorAction A u‖ ≤ ‖A‖ * ‖u‖ := Matrix.l2_opNorm_mulVec A u
  have hXD : ‖tensorAction (X * D) v‖ ≤ ‖D‖ * ‖tensorAction P v‖ := by
    rw [← hXDright, tensorAction_mul, tensorAction_mul]
    refine (haction X _).trans ?_
    exact (mul_le_of_le_one_left (norm_nonneg _) hX).trans (haction D _)
  have hDX : ‖tensorAction (D * X) v‖ ≤ ‖D‖ * ‖tensorAction Q v‖ := by
    rw [← hDXright, tensorAction_mul, tensorAction_mul]
    refine (haction D _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg D))
    exact (haction X _).trans (mul_le_of_le_one_left (norm_nonneg _) hX)
  have hsplit : ‖tensorAction (operatorCommutator X D) v‖ ^ 2 =
      ‖tensorAction (X * D) v‖ ^ 2 + ‖tensorAction (D * X) v‖ ^ 2 := by
    rw [operatorCommutator, tensorAction_sub']
    have h₁ : tensorAction Q (tensorAction (X * D) v) = tensorAction (X * D) v := by
      rw [← tensorAction_mul, hXDleft]
    have h₂ : tensorAction P (tensorAction (D * X) v) = tensorAction (D * X) v := by
      rw [← tensorAction_mul, hDXleft]
    have h := vacancy_disjoint_sq j (tensorAction (X * D) v) (tensorAction (D * X) v)
    change ‖tensorAction Q (tensorAction (X * D) v) - tensorAction P (tensorAction (D * X) v)‖ ^ 2 =
      ‖tensorAction Q (tensorAction (X * D) v)‖ ^ 2 +
        ‖tensorAction P (tensorAction (D * X) v)‖ ^ 2 at h
    rwa [h₁, h₂] at h
  apply le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  rw [hsplit]
  calc
    _ ≤ (‖D‖ * ‖tensorAction P v‖) ^ 2 + (‖D‖ * ‖tensorAction Q v‖) ^ 2 :=
      add_le_add (pow_le_pow_left₀ (norm_nonneg _) hXD 2) (pow_le_pow_left₀ (norm_nonneg _) hDX 2)
    _ = ‖D‖ ^ 2 * (‖tensorAction P v‖ ^ 2 + ‖tensorAction Q v‖ ^ 2) := by ring
    _ = _ := by rw [show ‖tensorAction P v‖ ^ 2 + ‖tensorAction Q v‖ ^ 2 = ‖v‖ ^ 2 from
      vacancy_split_sq j v, mul_pow]

theorem fullFlipTerm_exchange_vacancy (j : Site L) :
    fullFlipTerm j * siteVacancy j = (1 - siteVacancy j) * fullFlipTerm j := by
  ext x y
  rw [sub_mul, one_mul, Matrix.sub_apply, siteVacancy, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases h : canFlip y j ∧ x = flipAt y j
  · simp only [fullFlipTerm, h]
    cases hy : y j <;> norm_num [hy]
  · simp [fullFlipTerm, h]

theorem neighbor_vacancy_mul_flip {j k : Site L} (h : j = previous k ∨ j = next k) :
    fullFlipTerm k * siteVacancy j = fullFlipTerm k := by
  ext x y
  rw [siteVacancy, Matrix.mul_diagonal, fullFlipTerm]
  split
  · rename_i hf
    have hv : y j = false := by
      rcases h with rfl | rfl
      · exact hf.1.1
      · exact hf.1.2
    simp [hv]
  · simp

private theorem matrixFlow_agrees_on_sector {I : Type*} [Fintype I] [DecidableEq I]
    (Q X Y : Matrix I I ℂ) (hX : Commute Q X)
    (hXY : Q * X = Q * Y) (t : ℝ) : Q * matrixFlow X t = Q * matrixFlow Y t := by
  have hQt : Q * (t • X) = Q * (t • Y) := by rw [mul_smul_comm, mul_smul_comm, hXY]
  have hp (n : ℕ) : Q * (t • X) ^ n = Q * (t • Y) ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [pow_succ']
      calc
        _ = (t • X) * (Q * (t • X) ^ n) := by rw [← mul_assoc, ← mul_assoc, (hX.smul_right t).eq]
        _ = (t • X) * (Q * (t • Y) ^ n) := by rw [ih]
        _ = (Q * (t • X)) * (t • Y) ^ n := by rw [← mul_assoc, ← (hX.smul_right t).eq]
        _ = _ := by rw [hQt, mul_assoc]
  rw [matrixFlow, matrixFlow, NormedSpace.exp_eq_tsum (𝕂 := ℂ),
    ← (NormedSpace.expSeries_summable' (𝕂 := ℂ) (t • X)).tsum_mul_left Q,
    ← (NormedSpace.expSeries_summable' (𝕂 := ℂ) (t • Y)).tsum_mul_left Q]
  apply tsum_congr
  intro n
  rw [mul_smul_comm, mul_smul_comm, hp n]

/-- If the generators coincide on a common invariant sector, their conjugations
of any observable preserving that sector coincide there as well. -/
theorem matrixConjugation_agrees_on_sector {I : Type*} [Fintype I] [DecidableEq I]
    (Q X Y A : Matrix I I ℂ) (hX : Commute Q X) (hY : Commute Q Y) (hA : Commute Q A)
    (hXY : Q * X = Q * Y) (t : ℝ) :
    Q * (matrixConjugation X t A - matrixConjugation Y t A) = 0 := by
  rw [mul_sub, sub_eq_zero]
  have hu (u : ℝ) := matrixFlow_agrees_on_sector Q X Y hX hXY u
  have he (u : ℝ) := ((hY.smul_right u).exp_right).eq
  change Q * (matrixFlow X t * A * matrixFlow X (-t)) =
    Q * (matrixFlow Y t * A * matrixFlow Y (-t))
  calc
    _ = (Q * matrixFlow X t) * A * matrixFlow X (-t) := by noncomm_ring
    _ = matrixFlow Y t * A * (Q * matrixFlow X (-t)) := by
      rw [hu t]
      rw [show Q * matrixFlow Y t = matrixFlow Y t * Q from he t]
      calc
        _ = matrixFlow Y t * (Q * A) * matrixFlow X (-t) := by noncomm_ring
        _ = _ := by rw [hA.eq]; noncomm_ring
    _ = matrixFlow Y t * A * (Q * matrixFlow Y (-t)) := by rw [hu (-t)]
    _ = matrixFlow Y t * (A * Q) * matrixFlow Y (-t) := by noncomm_ring
    _ = matrixFlow Y t * (Q * A) * matrixFlow Y (-t) := by rw [hA.eq]
    _ = matrixFlow Y t * Q * A * matrixFlow Y (-t) := by noncomm_ring
    _ = _ := by rw [← show Q * matrixFlow Y t = matrixFlow Y t * Q from he t]; noncomm_ring

theorem projected_boundary_commutator_le (j : Site L) (B Y Z A : FullMatrix L)
    (hB : ‖B‖ ≤ 1) (hBflip : B * siteVacancy j = (1 - siteVacancy j) * B)
    (hBZ : Commute B Z) (hBA : Commute B A)
    (hY : Commute (siteVacancy j) Y) (hZ : Commute (siteVacancy j) Z)
    (hA : Commute (siteVacancy j) A) (hYZ : (1 - siteVacancy j) * (Y - Z) = 0) (t : ℝ) :
    ‖operatorCommutator B (matrixConjugation Y t A)‖ ≤
      ‖matrixConjugation Y t A - matrixConjugation Z t A‖ := by
  let P := siteVacancy j
  let Q : FullMatrix L := 1 - P
  let D := matrixConjugation Y t A - matrixConjugation Z t A
  have hQY : Commute Q Y := (Commute.one_left Y).sub_left hY
  have hQZ : Commute Q Z := (Commute.one_left Z).sub_left hZ
  have hQA : Commute Q A := (Commute.one_left A).sub_left hA
  have hsame : Q * Y = Q * Z := by
    change Q * (Y - Z) = 0 at hYZ
    rwa [mul_sub, sub_eq_zero] at hYZ
  have hQD : Q * D = 0 := matrixConjugation_agrees_on_sector Q Y Z A hQY hQZ hQA hsame t
  have hPD : P * D = D := by
    change (1 - P) * D = 0 at hQD
    rw [sub_mul, one_mul, sub_eq_zero] at hQD
    exact hQD.symm
  have hcomm : Commute P D :=
    (commute_matrixConjugation hY hA t).sub_right (commute_matrixConjugation hZ hA t)
  have heq : operatorCommutator B D = operatorCommutator B (matrixConjugation Y t A) := by
    simp only [D, operatorCommutator, mul_sub, sub_mul, (commute_matrixConjugation hBZ hBA t).eq]
    abel
  rw [← heq]
  exact vacancy_supported_commutator_le j B D hB hBflip hPD (hcomm.eq.symm.trans hPD)

theorem cut_boundary_flip_commutator_le (hL : 73 ≤ L) (S : Finset (Site L))
    {i j k : Site L} (hi : i ∉ S) (hji : j ≠ i) (hjk : j ≠ k)
    (hneighbor : j = previous i ∨ j = next i)
    (hS : ∀ a ∈ S, 1 ≤ a.val ∧ a.val ≤ 71 ∧ (j.val + 2 ≤ a.val ∨ a.val + 2 ≤ j.val))
    (t : ℝ) :
    let B := realtimeGenerator (fullFlipTerm j)
    let Y := cutGenerator (insert i S)
    let Z := cutGenerator S
    let A := siteVacancy k
    ‖operatorCommutator B (matrixConjugation Y t A)‖ ≤
      ‖matrixConjugation Y t A - matrixConjugation Z t A‖ := by
  let B := realtimeGenerator (fullFlipTerm j)
  let Y := cutGenerator (insert i S)
  let Z := cutGenerator S
  let A := siteVacancy k
  let P := siteVacancy j
  have hB : ‖B‖ ≤ 1 := by
    simpa [B, realtimeGenerator, norm_smul] using fullFlipTerm_norm_le (by omega : 2 ≤ L) j
  have hflip : B * P = (1 - P) * B := by
    simp only [B, P, realtimeGenerator, smul_mul_assoc, mul_smul_comm, fullFlipTerm_exchange_vacancy]
  have hBZ : Commute B Z := by
    unfold Z cutGenerator
    apply Commute.sum_right
    intro a ha
    obtain ⟨hlo, hhi, hsep⟩ := hS a ha
    exact ((cut_flip_terms_commute_of_separation hL hlo hhi hsep).smul_left
      (-Complex.I)).smul_right (-Complex.I)
  have hBA : Commute B A := (fullFlipTerm_siteVacancy_commute hjk).smul_left (-Complex.I)
  have hPterm (a : Site L) (ha : j ≠ a) : Commute P (realtimeGenerator (fullFlipTerm a)) :=
    ((fullFlipTerm_siteVacancy_commute ha.symm).smul_left (-Complex.I)).symm
  have hjS (a : Site L) (ha : a ∈ S) : j ≠ a := by
    intro he
    have hsep := (hS a ha).2.2
    rw [he] at hsep
    omega
  have hPZ : Commute P Z := by
    unfold Z cutGenerator
    apply Commute.sum_right
    intro a ha
    exact hPterm a (hjS a ha)
  have hdiff : Y - Z = realtimeGenerator (fullFlipTerm i) := by
    simp only [Y, Z, cutGenerator, Finset.sum_insert hi]
    abel
  have hY : Y = realtimeGenerator (fullFlipTerm i) + Z := by
    simp [Y, Z, cutGenerator, Finset.sum_insert hi]
  have hPY : Commute P Y := by rw [hY]; exact (hPterm i hji).add_right hPZ
  have hPA : Commute P A := by
    change P * A = A * P
    simp only [P, A, siteVacancy, Matrix.diagonal_mul_diagonal, mul_comm]
  have hPi : P * realtimeGenerator (fullFlipTerm i) = realtimeGenerator (fullFlipTerm i) := by
    rw [(hPterm i hji).eq]
    simp only [P, realtimeGenerator, smul_mul_assoc, neighbor_vacancy_mul_flip hneighbor]
  have hzero : (1 - P) * (Y - Z) = 0 := by rw [hdiff, sub_mul, one_mul, hPi, sub_self]
  exact projected_boundary_commutator_le j B Y Z A hB hflip hBZ hBA hPY hPZ hPA hzero t

private theorem hasDerivAt_power_over_factorial (n : ℕ) (C u : ℝ) :
    HasDerivAt (fun v => C * v ^ (n + 1) / ((n + 1)! : ℕ)) (C * u ^ n / (n ! : ℕ)) u := by
  convert (((hasDerivAt_id u).pow (n + 1)).const_mul C).div_const ((n + 1)! : ℕ) using 1
  · funext v
    rfl
  · simp only [id_eq, Nat.add_sub_cancel, mul_one, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one]
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    have hf : ((n ! : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    field_simp

private theorem matrixConjugation_diff_le_power {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (X Y A : Matrix I I ℂ) (hX : star X = -X) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) (C : ℝ)
    (h : ∀ u ∈ Set.Ico (0 : ℝ) t,
      ‖operatorCommutator (Y - X) (matrixConjugation Y u A)‖ ≤ C * u ^ n / (n ! : ℕ)) :
    ‖matrixConjugation Y t A - matrixConjugation X t A‖ ≤ C * t ^ (n + 1) / ((n + 1)! : ℕ) := by
  refine matrixConjugation_diff_le X Y A ht (fun u => C * u ^ (n + 1) / ((n + 1)! : ℕ))
    (fun u => C * u ^ n / (n ! : ℕ)) (by simp) (hasDerivAt_power_over_factorial n C) ?_
  intro u hu
  exact (matrixConjugation_contractive X _ hX _).trans (h u hu)

/-- Only the first comparison uses the general commutator bound. In the
remaining comparisons the supported difference supplies the next increment. -/
theorem matrixConjugation_projected_boundary_chain {I : Type*} [Fintype I] [DecidableEq I]
    [Nonempty I] (G B : ℕ → Matrix I I ℂ) (A : Matrix I I ℂ)
    (hskew : ∀ n, star (G n) = -G n) (hdiff : ∀ n, G n - G (n + 1) = B n)
    (hB₀ : ‖B 0‖ ≤ 1)
    (hstep : ∀ n u, 0 ≤ u → ‖operatorCommutator (B (n + 1)) (matrixConjugation (G (n + 1)) u A)‖ ≤
      ‖matrixConjugation (G (n + 1)) u A - matrixConjugation (G n) u A‖) :
    ∀ n t, 0 ≤ t → ‖matrixConjugation (G n) t A - matrixConjugation (G (n + 1)) t A‖ ≤
      2 * ‖A‖ * t ^ (n + 1) / ((n + 1)! : ℕ) := by
  intro n
  induction n with
  | zero =>
    intro t ht
    apply matrixConjugation_diff_le_power (G 1) (G 0) A (hskew 1) ht 0
    intro u _
    rw [hdiff 0]
    simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
    refine (operatorCommutator_norm_le _ _).trans ?_
    have h := matrixConjugation_contractive (G 0) A (hskew 0) u
    calc
      _ ≤ (2 * 1) * ‖A‖ := by gcongr
      _ = _ := by ring
  | succ n ih =>
    intro t ht
    apply matrixConjugation_diff_le_power (G (n + 2)) (G (n + 1)) A (hskew (n + 2)) ht (n + 1)
    intro u hu
    rw [hdiff (n + 1)]
    refine (hstep n u hu.1).trans ?_
    rw [norm_sub_rev]
    exact ih u hu.1

end PXP


open Matrix
open scoped Classical Matrix.Norms.L2Operator

noncomputable section
namespace PXP

variable {L : ℕ}

/-- The centers grow from site 20 towards one of the two cut boundaries. -/
private def shortSides (L : ℕ) (reverse : Bool) (n : ℕ) : Finset (Site L) :=
  if reverse then centersIn L 1 (min (19 + n) 40) else centersIn L (21 - n) 39

private def shortEdge (hL : 76 ≤ L) (reverse : Bool) (n : ℕ) : Site L :=
  cutSite hL (if reverse then 20 + min n 20 else 20 - n) (by split <;> omega)

private theorem shortSides_step (hL : 76 ≤ L) (reverse : Bool) {n : ℕ} (hn : n ≤ 20) :
    shortSides L reverse (n + 1) = insert (shortEdge hL reverse n) (shortSides L reverse n) := by
  ext i
  cases reverse <;>
    simp only [shortSides, shortEdge, cutSite, Bool.false_eq_true, ite_false, ite_true,
      mem_centersIn, Finset.mem_insert, Fin.ext_iff] <;> omega

private theorem shortEdge_notMem (hL : 76 ≤ L) (reverse : Bool) {n : ℕ} (hn : n ≤ 20) :
    shortEdge hL reverse n ∉ shortSides L reverse n := by
  cases reverse <;>
    simp only [shortSides, shortEdge, cutSite, Bool.false_eq_true, ite_false, ite_true,
      mem_centersIn] <;> omega

private theorem shortSides_saturated (reverse : Bool) {n : ℕ} (hn : 20 < n) :
    shortSides L reverse (n + 1) = shortSides L reverse n := by
  ext i
  cases reverse <;>
    simp only [shortSides, Bool.false_eq_true, ite_false, ite_true, mem_centersIn] <;> omega

private theorem shortSides_twenty (reverse : Bool) : shortSides L reverse 20 = centersIn L 1 39 := by
  cases reverse <;> rfl

private def shortIncrement (hL : 76 ≤ L) (reverse : Bool) (n : ℕ) : FullMatrix L :=
  if n ≤ 20 then -realtimeGenerator (fullFlipTerm (shortEdge hL reverse n)) else 0

private theorem shortGenerator_step (hL : 76 ≤ L) (reverse : Bool) (n : ℕ) :
    cutGenerator (shortSides L reverse n) - cutGenerator (shortSides L reverse (n + 1)) =
      shortIncrement hL reverse n := by
  by_cases hn : n ≤ 20
  · rw [shortSides_step hL reverse hn]
    simp only [cutGenerator, Finset.sum_insert (shortEdge_notMem hL reverse hn), shortIncrement, ite_eq_left hn]
    abel
  · rw [shortSides_saturated reverse (by omega : 20 < n)]
    simp [shortIncrement, hn]

private theorem short_boundary_step (hL : 76 ≤ L) (reverse : Bool) {n : ℕ} (hn : n + 1 ≤ 20) (t : ℝ) :
    let B := realtimeGenerator (fullFlipTerm (shortEdge hL reverse (n + 1)))
    let P := siteVacancy (cutSite hL 20 (by decide))
    let Y := cutGenerator (shortSides L reverse (n + 1))
    let Z := cutGenerator (shortSides L reverse n)
    ‖operatorCommutator B (matrixConjugation Y t P)‖ ≤
      ‖matrixConjugation Y t P - matrixConjugation Z t P‖ := by
  let i := shortEdge hL reverse n
  let j := shortEdge hL reverse (n + 1)
  let k := cutSite hL 20 (by decide)
  have hji : j ≠ i := by
    rw [ne_eq, Fin.ext_iff]
    cases reverse <;> simp only [i, j, shortEdge, cutSite, Bool.false_eq_true, ite_false, ite_true] <;> omega
  have hjk : j ≠ k := by
    rw [ne_eq, Fin.ext_iff]
    cases reverse <;> simp only [j, k, shortEdge, cutSite, Bool.false_eq_true, ite_false, ite_true] <;> omega
  have hneighbor : j = previous i ∨ j = next i := by
    cases reverse
    · left
      apply Fin.ext
      rw [previous_value]
      simp only [i, j, shortEdge, cutSite, Bool.false_eq_true, ite_false]
      rw [ite_eq_right (by omega)]
      omega
    · right
      apply Fin.ext
      rw [next_value]
      simp only [i, j, shortEdge, cutSite, ite_true]
      rw [ite_eq_right (by omega)]
      omega
  have hS (a : Site L) (ha : a ∈ shortSides L reverse n) :
      1 ≤ a.val ∧ a.val ≤ 71 ∧ (j.val + 2 ≤ a.val ∨ a.val + 2 ≤ j.val) := by
    cases reverse <;>
      simp only [shortSides, j, shortEdge, cutSite, Bool.false_eq_true, ite_false, ite_true,
        mem_centersIn] at ha ⊢ <;> omega
  dsimp only
  rw [shortSides_step hL reverse (by omega : n ≤ 20)]
  exact cut_boundary_flip_commutator_le (by omega) (shortSides L reverse n)
    (shortEdge_notMem hL reverse (by omega)) hji hjk hneighbor hS t

private theorem short_side_diff_bound (hL : 76 ≤ L) (reverse : Bool) (n : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    let P := siteVacancy (cutSite hL 20 (by decide))
    ‖matrixConjugation (cutGenerator (shortSides L reverse n)) t P -
      matrixConjugation (cutGenerator (shortSides L reverse (n + 1))) t P‖ ≤
      2 * t ^ (n + 1) / ((n + 1)! : ℕ) := by
  let P := siteVacancy (cutSite hL 20 (by decide))
  let G (k : ℕ) := cutGenerator (shortSides L reverse k)
  let B := shortIncrement hL reverse
  have hB₀ : ‖B 0‖ ≤ 1 := by
    simpa [B, shortIncrement, realtimeGenerator, norm_smul] using
      fullFlipTerm_norm_le (by omega : 2 ≤ L) (shortEdge hL reverse 0)
  have hstep (k : ℕ) (u : ℝ) (_hu : 0 ≤ u) :
      ‖operatorCommutator (B (k + 1)) (matrixConjugation (G (k + 1)) u P)‖ ≤
        ‖matrixConjugation (G (k + 1)) u P - matrixConjugation (G k) u P‖ := by
    by_cases hk : k + 1 ≤ 20
    · simpa only [B, G, P, shortIncrement, ite_eq_left hk, operatorCommutator_neg_left, norm_neg]
        using short_boundary_step hL reverse hk u
    · simp [B, shortIncrement, hk, operatorCommutator]
  refine (matrixConjugation_projected_boundary_chain G B P (fun _ => cutGenerator_skew (by omega) _)
    (shortGenerator_step hL reverse) hB₀ hstep n t ht).trans ?_
  have hp := siteVacancy_norm_le (cutSite hL 20 (by decide))
  calc
    _ ≤ (2 * 1) * t ^ (n + 1) / ((n + 1)! : ℕ) := by gcongr
    _ = _ := by ring

theorem short_omitted_bare_commutator_bound (hL : 76 ≤ L) (t : ℝ) (ht : 0 ≤ t) :
    let P := siteVacancy (cutSite hL 20 (by decide))
    let Y := cutGenerator (centersIn L 1 39)
    ‖operatorCommutator (realtimeGenerator (fullPXP L) - Y) (matrixConjugation Y t P)‖ ≤
      4 * t ^ 20 / (20 ! : ℕ) := by
  have hside (reverse : Bool) :
      ‖operatorCommutator (realtimeGenerator (fullFlipTerm (shortEdge hL reverse 20)))
        (matrixConjugation (cutGenerator (centersIn L 1 39)) t (siteVacancy (cutSite hL 20 (by decide))))‖ ≤
          2 * t ^ 20 / (20 ! : ℕ) := by
    have hstep := short_boundary_step hL reverse (n := 19) (by decide) t
    dsimp only at hstep
    rw [norm_sub_rev] at hstep
    have h := hstep.trans (short_side_diff_bound hL reverse 19 t ht)
    rwa [show 19 + 1 = 20 by decide, shortSides_twenty] at h
  have h := omitted_bare_commutator_of_adjacent hL (m := 40) (by decide) (by decide)
    (cutSite hL 20 (by decide)) (by change 20 < 40; decide) t _ _ (hside false) (hside true)
  exact h.trans_eq (by ring)

theorem short_cut_parent_conjugation_diff_bound (hL : 76 ≤ L) (r : ℕ) (terms : Interaction L)
    (ha : IsAdmissible r terms) (t : ℝ) (ht : 0 ≤ t) :
    let P := siteVacancy (cutSite hL 20 (by decide))
    let Y := cutGenerator (centersIn L 1 39)
    let X := realtimeGenerator (fullPXP L + deformation terms)
    ‖matrixConjugation Y t P - matrixConjugation X t P‖ ≤
      4 * t ^ 21 / (21 ! : ℕ) + 2 * t * 41 * interactionNorm terms := by
  exact cut_parent_conjugation_diff_of_bare (m := 40) (by omega) (by omega)
    (i := cutSite hL 20 (by decide)) (by change 20 ≤ 40; decide) r terms ha t ht
    (fun u => 4 * u ^ 21 / (21 ! : ℕ)) (fun u => 4 * u ^ 20 / (20 ! : ℕ))
    (by simp) (hasDerivAt_power_over_factorial 20 4) (short_omitted_bare_commutator_bound hL)

def shortCutVacancy := cutVacancyAt (20 : Site 41)

theorem shortCutVacancy_interval_of_grid
    (hgrid : ∀ k : ℕ, 213 ≤ k → k ≤ 302 → 1 / 30 ≤ shortCutVacancy ((k : ℝ) / 48)) :
    ∀ t : ℝ, 568 / 128 ≤ t → t ≤ 805 / 128 → 1 / 50 ≤ shortCutVacancy t := by
  intro t h₁ h₂
  obtain ⟨k, hk₁, hk₂, hd⟩ := PXPRevival.nearest_short_grid_point h₁ h₂
  have hb := cutVacancyAt_abs_sub_le (by decide : 2 ≤ 41) (j := (20 : Site 41))
    (mem_centersIn.mpr (by decide)) t ((k : ℝ) / 48)
  change |shortCutVacancy t - shortCutVacancy ((k : ℝ) / 48)| ≤ _ at hb
  have hl := (abs_le.mp (hb.trans hd)).1
  linarith only [hl, hgrid k hk₁ hk₂]

theorem pxp_fixed_range_obstruction_of_short_grid
    (hgrid : ∀ k : ℕ, 213 ≤ k → k ≤ 302 → 1 / 30 ≤ shortCutVacancy ((k : ℝ) / 48))
    (r : ℕ) (minGap : ℝ) :
    ∃ (c : ℝ) (L₀ : ℕ), 0 < c ∧
      ∀ (L : ℕ), 2 ≤ L → L₀ ≤ L → Even L →
        ∀ (terms : Interaction L), IsAdmissible r terms →
          HasExactNeelTower (parent terms) minGap → c ≤ interactionNorm terms := by
  refine pxp_fixed_range_obstruction_of_finite_cut_bound (by decide) (by decide)
    (20 : Site 41) (by decide) (shortCutVacancy_interval_of_grid hgrid) ?_ r minGap
  intro L h76 r terms ha t htlo hthi hsmall
  have hp : 0 ≤ t := by linarith only [htlo]
  refine (short_cut_parent_conjugation_diff_bound h76 r terms ha t hp).trans_lt ?_
  have hBare : 4 * t ^ 21 / (21 ! : ℕ) < 1 / 100 := by
    calc
      _ ≤ 4 * (805 / 128 : ℝ) ^ 21 / (21 ! : ℕ) := by gcongr
      _ < _ := by norm_num [Nat.factorial]
  have heps : interactionNorm terms ≤ 1 / 100000 := hsmall.trans (min_le_left _ _)
  have hdef : 2 * t * 41 * interactionNorm terms < 1 / 100 := calc
    _ ≤ 2 * t * 41 * (1 / 100000) := by gcongr
    _ ≤ 2 * (805 / 128) * 41 * (1 / 100000) := by gcongr
    _ < _ := by norm_num
  linarith only [hBare, hdef]

end PXP


open Matrix
open scoped Classical Matrix.Norms.L2Operator

noncomputable section
namespace PXPRevival

/-- An open tensor train with two-dimensional physical indices and explicit
bond dimensions at its ends. -/
inductive TensorTrain : ℕ → ℕ → ℕ → Type
  | empty (d : ℕ) : TensorTrain 0 d d
  | snoc {n a b c : ℕ} (prior : TensorTrain n a b)
      (site : Bool → Matrix (Fin b) (Fin c) ℂ) : TensorTrain (n + 1) a c

namespace TensorTrain

variable {n m p a b c d : ℕ}

def contract (bits : ℕ → Bool) :
    {n a b : ℕ} → TensorTrain n a b → Matrix (Fin a) (Fin b) ℂ
  | _, _, _, .empty _ => 1
  | _, _, _, @snoc k _ _ _ prior site => contract bits prior * site (bits k)

def append (A : TensorTrain n a b) : {m c : ℕ} → TensorTrain m b c → TensorTrain (n + m) a c
  | _, _, .empty _ => A
  | _, _, .snoc prior site => .snoc (append A prior) site

theorem contract_congr (A : TensorTrain n a b) {bits other : ℕ → Bool}
    (h : ∀ i < n, bits i = other i) : A.contract bits = A.contract other := by
  induction A with
  | empty => rfl
  | @snoc k _ _ _ prior site ih =>
    simp only [contract]
    rw [ih (fun i hi => h i (by omega)), h k (by omega)]

theorem contract_append (A : TensorTrain n a b) (B : TensorTrain m b c) (bits : ℕ → Bool) :
    (A.append B).contract bits = A.contract bits * B.contract (fun i => bits (n + i)) := by
  induction B with
  | empty => simp only [append, contract, Matrix.mul_one]
  | snoc prior site ih =>
    simp only [append, contract, ih, Matrix.mul_assoc]
    rfl

def configurationBits (bits : Fin n → Bool) (i : ℕ) : Bool :=
  if hi : i < n then bits ⟨i, hi⟩ else false

def contractConfiguration (A : TensorTrain n a b) (bits : Fin n → Bool) : Matrix (Fin a) (Fin b) ℂ :=
  A.contract (configurationBits bits)

theorem contractConfiguration_append (A : TensorTrain n a b) (B : TensorTrain m b c)
    (bits : Fin (n + m) → Bool) :
    (A.append B).contractConfiguration bits =
      A.contractConfiguration (fun i => bits (Fin.castAdd m i)) *
        B.contractConfiguration (fun j => bits (Fin.natAdd n j)) := by
  rw [contractConfiguration, contract_append]
  apply congrArg₂ (· * ·)
  · apply contract_congr
    intro i hi
    have htotal : i < n + m := by omega
    simp [configurationBits, hi, htotal]
  · apply contract_congr
    intro j hj
    have htotal : n + j < n + m := by omega
    simp [configurationBits, hj, htotal]

/-- View the prefix contraction as a matrix with a combined outer and physical row index. -/
def leftEnvironment (A : TensorTrain n a b) : Matrix (Fin a × (Fin n → Bool)) (Fin b) ℂ :=
  fun i j => A.contractConfiguration i.2 i.1 j

/-- View the suffix contraction as a matrix with a combined physical and outer column index. -/
def rightEnvironment (A : TensorTrain n a b) : Matrix (Fin a) ((Fin n → Bool) × Fin b) ℂ :=
  fun i j => A.contractConfiguration j.1 i j.2

/-- Split a configuration into left, middle, and right words. The contraction
equals the local block state with the prefix and suffix as environments. -/
theorem contractConfiguration_eq_localBlockState (A : TensorTrain n a b) (C : TensorTrain m b c)
    (B : TensorTrain p c d) (bits : Fin (n + m + p) → Bool) (i : Fin a) (j : Fin d) :
    ((A.append C).append B).contractConfiguration bits i j =
      localBlockState A.leftEnvironment B.rightEnvironment C.contractConfiguration
        ((⟨i, fun k => bits (Fin.castAdd p (Fin.castAdd m k))⟩,
          fun k => bits (Fin.castAdd p (Fin.natAdd n k))),
          ⟨fun k => bits (Fin.natAdd (n + m) k), j⟩) := by
  rw [contractConfiguration_append, contractConfiguration_append]
  rfl

/-- The configuration is split into the three physical words of the contraction. -/
def blockCoordinates (n m p : ℕ) : (Fin (n + m + p) → Bool) ≃
    ((Fin 1 × (Fin n → Bool)) × (Fin m → Bool)) × ((Fin p → Bool) × Fin 1) where
  toFun x := ((⟨0, fun k => x (Fin.castAdd p (Fin.castAdd m k))⟩,
    fun k => x (Fin.castAdd p (Fin.natAdd n k))), ⟨fun k => x (Fin.natAdd (n + m) k), 0⟩)
  invFun y := Fin.append (Fin.append y.1.1.2 y.1.2) y.2.1
  left_inv x := by
    funext i
    refine Fin.addCases (fun l => ?_) (fun r => by simp) i
    refine Fin.addCases (fun l => by simp) (fun r => by simp) l
  right_inv y := by
    rcases y with ⟨⟨⟨i, left⟩, middle⟩, right, j⟩
    have hi : i = 0 := Subsingleton.elim _ _
    have hj : j = 0 := Subsingleton.elim _ _
    subst i j
    simp

/-- A closed tensor train is a state on the configuration basis. -/
def state (A : TensorTrain n 1 1) : EuclideanSpace ℂ (Fin n → Bool) :=
  WithLp.toLp 2 fun x => A.contractConfiguration x 0 0

/-- Place a matrix-valued physical block between two unchanged tensor trains. -/
def blockState (A : TensorTrain n 1 b) (B : TensorTrain p c 1)
    (C : (Fin m → Bool) → Matrix (Fin b) (Fin c) ℂ) : EuclideanSpace ℂ (Fin (n + m + p) → Bool) :=
  WithLp.toLp 2 fun x => localBlockState A.leftEnvironment B.rightEnvironment C (blockCoordinates n m p x)

theorem state_append_three (A : TensorTrain n 1 b) (C : TensorTrain m b c) (B : TensorTrain p c 1) :
    ((A.append C).append B).state = A.blockState B C.contractConfiguration := by
  rw [WithLp.ext_iff]
  funext x
  exact contractConfiguration_eq_localBlockState A C B x 0 0

theorem blockState_error_bound (A : TensorTrain n 1 b) (B : TensorTrain p c 1)
    (C D : (Fin m → Bool) → Matrix (Fin b) (Fin c) ℂ) :
    ‖A.blockState B C - A.blockState B D‖ ^ 2 ≤
      (‖A.leftEnvironment‖ * ‖B.rightEnvironment‖) ^ 2 * ∑ x, frobeniusSq (C x - D x) := by
  change ‖(WithLp.toLp 2 fun x =>
    (localBlockState A.leftEnvironment B.rightEnvironment C - localBlockState A.leftEnvironment
      B.rightEnvironment D) (blockCoordinates n m p x) : EuclideanSpace ℂ (Fin (n + m + p) → Bool))‖ ^ 2 ≤ _
  rw [euclidean_norm_sq_reindex]
  exact localBlockState_error_bound _ _ _ _

theorem state_replace_block_error (A : TensorTrain n 1 b) (B : TensorTrain p c 1)
    (C D : TensorTrain m b c) (hnp : n + p ≤ 73)
    (hA : TensorSqBounds A.leftEnvironment ((1 - 1 / 131072 : ℝ) ^ n) ((1 + 1 / 131072 : ℝ) ^ n))
    (hB : TensorSqBounds B.rightEnvironmentᴴ ((1 - 1 / 131072 : ℝ) ^ p) ((1 + 1 / 131072 : ℝ) ^ p))
    (err : ℝ) (herr : 0 ≤ err)
    (hblock : ∑ x, frobeniusSq (C.contractConfiguration x - D.contractConfiguration x) ≤ err ^ 2) :
    ‖((A.append C).append B).state - ((A.append D).append B).state‖ ≤ (101 / 100 : ℝ) * err := by
  have hnorm := (canonical_environment_joint_bounds hnp hA hB).1
  rw [state_append_three, state_append_three]
  apply le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (by norm_num) herr)
  rw [mul_pow]
  refine (blockState_error_bound A B _ _).trans ?_
  have hsq := pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hnorm 2
  exact mul_le_mul hsq hblock (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)

end TensorTrain
end PXPRevival


open Matrix PXP
open scoped Classical Matrix.Norms.L2Operator

noncomputable section
namespace PXPRevival.TensorTrain

variable {n p b c : ℕ}

def blockSite (n p : ℕ) (i : Fin 3) : Site (n + 3 + p) := Fin.castAdd p (Fin.natAdd n i)

private theorem blockSite_previous (n p : ℕ) : previous (blockSite n p 1) = blockSite n p 0 := by
  apply Fin.ext
  rw [previous_value]
  change (if n + 1 = 0 then n + 3 + p - 1 else n + 1 - 1) = n + 0
  rw [ite_eq_right (by omega : n + 1 ≠ 0)]
  omega

private theorem blockSite_next (n p : ℕ) : next (blockSite n p 1) = blockSite n p 2 := by
  apply Fin.ext
  rw [next_value]
  change (if n + 1 + 1 = n + 3 + p then 0 else n + 1 + 1) = n + 2
  rw [ite_eq_right (by omega : n + 1 + 1 ≠ n + 3 + p)]

private theorem blockSite_injective : Function.Injective (blockSite n p) := by
  intro i j h
  have he : n + i.val = n + j.val := congrArg Fin.val h
  exact Fin.ext (by omega)

private theorem canFlip_block (x : Configuration (n + 3 + p)) :
    canFlip x (blockSite n p 1) ↔ canFlip (blockCoordinates n 3 p x).1.2 (1 : Site 3) := by
  unfold canFlip
  rw [blockSite_previous, blockSite_next]
  rw [show previous (1 : Site 3) = 0 by decide, show next (1 : Site 3) = 2 by decide]
  rfl

private theorem blockCoordinates_flip (x : Configuration (n + 3 + p)) :
    blockCoordinates n 3 p (flipAt x (blockSite n p 1)) =
      (((blockCoordinates n 3 p x).1.1, flipAt (blockCoordinates n 3 p x).1.2 (1 : Site 3)),
        (blockCoordinates n 3 p x).2) := by
  refine Prod.ext (Prod.ext (Prod.ext rfl ?_) ?_) (Prod.ext ?_ rfl)
  · funext i
    change flipAt x (blockSite n p 1) (Fin.castAdd p (Fin.castAdd 3 i)) =
      x (Fin.castAdd p (Fin.castAdd 3 i))
    apply flipAt_other
    intro h
    have hv : i.val = n + 1 := congrArg Fin.val h
    have hi := i.isLt
    omega
  · funext i
    change flipAt x (blockSite n p 1) (blockSite n p i) =
      flipAt (blockCoordinates n 3 p x).1.2 (1 : Site 3) i
    by_cases hi : i = 1
    · subst i
      rw [flipAt_same, flipAt_same]
      rfl
    · rw [flipAt_other x (fun h => hi (blockSite_injective h)), flipAt_other _ hi]
      rfl
  · funext i
    change flipAt x (blockSite n p 1) (Fin.natAdd (n + 3) i) = x (Fin.natAdd (n + 3) i)
    apply flipAt_other
    intro h
    have hv : n + 3 + i.val = n + 1 := congrArg Fin.val h
    omega

def rotateBlockCoefficients (cosine sine : ℂ) (C : Configuration 3 → Matrix (Fin b) (Fin c) ℂ)
    (x : Configuration 3) : Matrix (Fin b) (Fin c) ℂ :=
  if canFlip x (1 : Site 3) then cosine • C x +
    (if x 1 then sine else -sine) • C (flipAt x (1 : Site 3)) else C x

def rotateBlock (t : ℝ) (C : Configuration 3 → Matrix (Fin b) (Fin c) ℂ) :
    Configuration 3 → Matrix (Fin b) (Fin c) ℂ :=
  rotateBlockCoefficients (Complex.cos t) (Complex.sin t) C

/-- The exact three-site rotation changes only the center block of the open
train. The exterior contractions are identical before and after the gate. -/
theorem rotationAction_blockState (A : TensorTrain n 1 b) (B : TensorTrain p c 1)
    (C : Configuration 3 → Matrix (Fin b) (Fin c) ℂ) (t : ℝ) :
    rotationAction (blockSite n p 1, t) (A.blockState B C) = A.blockState B (rotateBlock t C) := by
  rw [WithLp.ext_iff]
  funext x
  change (rotationGate (blockSite n p 1) t).mulVec (A.blockState B C).ofLp x =
    (A.blockState B (rotateBlock t C)) x
  rw [rotationGate, local_rotation_mulVec (by omega), canFlip_block]
  by_cases hf : canFlip (blockCoordinates n 3 p x).1.2 (1 : Site 3)
  · rw [ite_eq_left hf]
    simp only [blockState, WithLp.ofLp_toLp, rotateBlock, rotateBlockCoefficients, hf, ite_true, blockCoordinates_flip,
      localBlockState, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rfl
  · simp only [hf, ite_false, blockState, rotateBlock, rotateBlockCoefficients, localBlockState]

/-- A certified block residual gives the global error of one gate after all
left and right environment tensors are contracted. -/
theorem rotationAction_replace_block_error (A : TensorTrain n 1 b) (B : TensorTrain p c 1)
    (C D : TensorTrain 3 b c) (t : ℝ) (hnp : n + p ≤ 73)
    (hA : TensorSqBounds A.leftEnvironment ((1 - 1 / 131072 : ℝ) ^ n) ((1 + 1 / 131072 : ℝ) ^ n))
    (hB : TensorSqBounds B.rightEnvironmentᴴ ((1 - 1 / 131072 : ℝ) ^ p) ((1 + 1 / 131072 : ℝ) ^ p))
    (err : ℝ) (herr : 0 ≤ err)
    (hblock : ∑ x, frobeniusSq (D.contractConfiguration x - rotateBlock t C.contractConfiguration x) ≤
      err ^ 2) :
    ‖((A.append D).append B).state - rotationAction (blockSite n p 1, t) ((A.append C).append B).state‖ ≤
      (101 / 100 : ℝ) * err := by
  have hnorm := (canonical_environment_joint_bounds hnp hA hB).1
  rw [state_append_three, state_append_three, rotationAction_blockState]
  apply le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (by norm_num) herr)
  rw [mul_pow]
  refine (blockState_error_bound A B _ _).trans ?_
  have hsq := pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hnorm 2
  exact mul_le_mul hsq hblock (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)

theorem blockState_vacancy_norm_sq (A : TensorTrain n 1 b) (B : TensorTrain p c 1)
    (C : Configuration 1 → Matrix (Fin b) (Fin c) ℂ) :
    ‖tensorAction (siteVacancy (Fin.castAdd p (Fin.natAdd n (0 : Fin 1)))) (A.blockState B C)‖ ^ 2 =
      frobeniusSq (A.leftEnvironment * C (fun _ => false) * B.rightEnvironment) := by
  let w : Configuration 1 := fun _ => false
  let j : Site (n + 1 + p) := Fin.castAdd p (Fin.natAdd n (0 : Fin 1))
  let E := blockCoordinates n 1 p
  let v := localBlockState A.leftEnvironment B.rightEnvironment C
  let u : ((Fin 1 × Configuration n) × Configuration 1) × (Configuration p × Fin 1) → ℂ :=
    fun x => if x.1.2 = w then v x else 0
  have he : tensorAction (siteVacancy j) (A.blockState B C) = WithLp.toLp 2 (fun x => u (E x)) := by
    rw [WithLp.ext_iff]
    funext x
    change tensorAction (siteVacancy j) (A.blockState B C) x = u (E x)
    rw [vacancy_action]
    have hword : (E x).1.2 = w ↔ x j = false := by
      constructor
      · exact fun h => congrFun h 0
      · intro h
        funext i
        have hi : i = 0 := Subsingleton.elim _ _
        subst i
        exact h
    change (if x j = false then v (E x) else 0) = (if (E x).1.2 = w then v (E x) else 0)
    by_cases h : x j = false <;> simp [h, hword]
  change ‖tensorAction (siteVacancy j) (A.blockState B C)‖ ^ 2 = _
  rw [he, euclidean_norm_sq_reindex]
  exact localBlockState_project_norm_sq A.leftEnvironment B.rightEnvironment C w

theorem blockState_vacancy_norm_sq_lower (A : TensorTrain n 1 b) (B : TensorTrain p c 1)
    (C : Configuration 1 → Matrix (Fin b) (Fin c) ℂ) (hnp : n + p ≤ 73)
    (hA : TensorSqBounds A.leftEnvironment ((1 - 1 / 131072 : ℝ) ^ n) ((1 + 1 / 131072 : ℝ) ^ n))
    (hB : TensorSqBounds B.rightEnvironmentᴴ ((1 - 1 / 131072 : ℝ) ^ p) ((1 + 1 / 131072 : ℝ) ^ p)) :
    (99 / 100 : ℝ) ^ 2 * frobeniusSq (C (fun _ => false)) ≤
      ‖tensorAction (siteVacancy (Fin.castAdd p (Fin.natAdd n (0 : Fin 1)))) (A.blockState B C)‖ ^ 2 := by
  rw [blockState_vacancy_norm_sq]
  exact (canonical_environment_joint_bounds hnp hA hB).2 _

theorem rotateBlockCoefficients_error
    (C : Configuration 3 → Matrix (Fin b) (Fin c) ℂ) (c₁ s₁ c₂ s₂ : ℂ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hc : ‖c₂ - c₁‖ ≤ δ) (hs : ‖s₂ - s₁‖ ≤ δ) :
    ∑ x, frobeniusSq (rotateBlockCoefficients c₂ s₂ C x - rotateBlockCoefficients c₁ s₁ C x) ≤
      (2 * δ) ^ 2 * ∑ x, frobeniusSq (C x) := by
  let e : Configuration 3 ≃ Configuration 3 :=
    ⟨fun x => flipAt x (1 : Site 3), fun x => flipAt x (1 : Site 3),
      fun x => flipAt_flipAt x _, fun x => flipAt_flipAt x _⟩
  have hflip (x : Configuration 3) : e x = flipAt x (1 : Site 3) := rfl
  have hterm (x : Configuration 3) (i : Fin b) (j : Fin c) :
      ‖(rotateBlockCoefficients c₂ s₂ C x - rotateBlockCoefficients c₁ s₁ C x) i j‖ ^ 2 ≤
        2 * δ ^ 2 * (‖C x i j‖ ^ 2 + ‖C (e x) i j‖ ^ 2) := by
    by_cases hf : canFlip x (1 : Site 3)
    · let z := if x 1 then s₂ - s₁ else -(s₂ - s₁)
      have hz : ‖z‖ ≤ δ := by dsimp [z]; split <;> simpa only [norm_neg] using hs
      have heq : (rotateBlockCoefficients c₂ s₂ C x - rotateBlockCoefficients c₁ s₁ C x) i j =
          (c₂ - c₁) * C x i j + z * C (e x) i j := by
        cases hx : x 1 <;> simp [rotateBlockCoefficients, hf, hx, z, hflip, Matrix.smul_apply, smul_eq_mul] <;> ring
      rw [heq]
      have hn : ‖(c₂ - c₁) * C x i j + z * C (e x) i j‖ ≤ δ * ‖C x i j‖ + δ * ‖C (e x) i j‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul]
        exact add_le_add (mul_le_mul_of_nonneg_right hc (norm_nonneg _))
          (mul_le_mul_of_nonneg_right hz (norm_nonneg _))
      refine (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans ?_
      nlinarith only [sq_nonneg (δ * ‖C x i j‖ - δ * ‖C (e x) i j‖)]
    · simp only [rotateBlockCoefficients, hf, ite_false, sub_self, Matrix.zero_apply, norm_zero,
        zero_pow (by decide : (2 : ℕ) ≠ 0)]
      positivity
  have he : ∑ x, frobeniusSq (C (e x)) = ∑ x, frobeniusSq (C x) :=
    e.sum_comp (fun x => frobeniusSq (C x))
  calc
    _ ≤ ∑ (x : Configuration 3), ∑ (i : Fin b), ∑ j : Fin c,
        2 * δ ^ 2 * (‖C x i j‖ ^ 2 + ‖C (e x) i j‖ ^ 2) :=
      Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm x i j
    _ = 2 * δ ^ 2 * ((∑ x, frobeniusSq (C x)) + ∑ x, frobeniusSq (C (e x))) := by
      simp only [frobeniusSq, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = _ := by rw [he]; ring

theorem short_rotateBlock_coefficient_error (C : Configuration 3 → Matrix (Fin b) (Fin c) ℂ)
    (half : Bool) (hC : ∑ x, frobeniusSq (C x) ≤ 4) :
    ∑ x, frobeniusSq (rotateBlockCoefficients ((shortRotationCosInt half : ℝ) / (dyadicScale : ℝ) : ℝ)
        ((shortRotationSinInt half : ℝ) / (dyadicScale : ℝ) : ℝ) C x -
      rotateBlock (shortRotationTime half) C x) ≤ (4 / (dyadicScale : ℝ)) ^ 2 := by
  obtain ⟨hc, hs⟩ := short_rotation_scalar_errors half
  rw [norm_sub_rev] at hc hs
  unfold rotateBlock
  refine (rotateBlockCoefficients_error C _ _ _ _ (by norm_num [dyadicScale]) hc hs).trans ?_
  refine (mul_le_mul_of_nonneg_left hC (sq_nonneg _)).trans_eq ?_
  ring

end PXPRevival.TensorTrain


open Matrix
open scoped Classical Matrix.Norms.L2Operator

noncomputable section
namespace PXPRevival.TensorTrain

variable {n a b c : ℕ}

def singleSite (Q : Bool → Matrix (Fin a) (Fin b) ℂ) : TensorTrain 1 a b :=
  (TensorTrain.empty a).snoc Q

theorem singleSite_contract (Q : Bool → Matrix (Fin a) (Fin b) ℂ) (x : Fin 1 → Bool) :
    (singleSite Q).contractConfiguration x = Q (x 0) := by
  simp [singleSite, contractConfiguration, contract, configurationBits]

def leftSiteMatrix (Q : Bool → Matrix (Fin a) (Fin b) ℂ) : Matrix (Fin a × Bool) (Fin b) ℂ :=
  fun i j => Q i.2 i.1 j

def rightSiteMatrix (Q : Bool → Matrix (Fin a) (Fin b) ℂ) : Matrix (Fin b × Bool) (Fin a) ℂ :=
  fun i j => (Q i.2)ᴴ i.1 j

private def leftExtensionRows (n a : ℕ) :
    (Fin a × (Fin (n + 1) → Bool)) ≃ ((Fin a × (Fin n → Bool)) × Bool) where
  toFun x := ((x.1, fun i => x.2 (Fin.castAdd 1 i)), x.2 (Fin.natAdd n 0))
  invFun y := (y.1.1, Fin.append y.1.2 (fun _ : Fin 1 => y.2))
  left_inv x := by
    refine Prod.ext rfl ?_
    funext i
    refine Fin.addCases (fun l => by simp) (fun r => ?_) i
    have hr : r = 0 := Subsingleton.elim _ _
    subst r
    simp
  right_inv y := by rcases y with ⟨⟨i, x⟩, z⟩; simp

private def rightExtensionRows (n b : ℕ) :
    ((Fin (1 + n) → Bool) × Fin b) ≃ (((Fin n → Bool) × Fin b) × Bool) where
  toFun x := ((fun i => x.1 (Fin.natAdd 1 i), x.2), x.1 (Fin.castAdd n 0))
  invFun y := (Fin.append (fun _ : Fin 1 => y.2) y.1.1, y.1.2)
  left_inv x := by
    refine Prod.ext ?_ rfl
    funext i
    refine Fin.addCases (fun l => ?_) (fun r => by simp) i
    have hl : l = 0 := Subsingleton.elim _ _
    subst l
    simp
  right_inv y := by rcases y with ⟨⟨x, j⟩, z⟩; simp

private theorem copyAlong_mul_entry {I J K M : Type*} [DecidableEq K] [Fintype J] [Fintype K]
    (A : Matrix I J ℂ) (Q : Matrix (J × K) M ℂ) (i : I) (k : K) (j : M) :
    (copyAlong (K := K) A * Q : Matrix (I × K) M ℂ) (i, k) j = ∑ l : J, A i l * Q (l, k) j := by
  simp [Matrix.mul_apply, copyAlong, Fintype.sum_prod_type, ite_mul]

theorem leftEnvironment_extend (A : TensorTrain n a b) (Q : Bool → Matrix (Fin b) (Fin c) ℂ)
    (hA : TensorSqBounds A.leftEnvironment ((1 - 1 / 131072 : ℝ) ^ n) ((1 + 1 / 131072 : ℝ) ^ n))
    (hQ : ‖(leftSiteMatrix Q)ᴴ * leftSiteMatrix Q - 1‖ ≤ 1 / 131072) :
    TensorSqBounds (A.snoc Q).leftEnvironment
      ((1 - 1 / 131072 : ℝ) ^ (n + 1)) ((1 + 1 / 131072 : ℝ) ^ (n + 1)) := by
  let E : Matrix ((Fin a × (Fin n → Bool)) × Bool) (Fin c) ℂ :=
    copyAlong (K := Bool) A.leftEnvironment * leftSiteMatrix Q
  have he : (A.snoc Q).leftEnvironment = fun i j => E (leftExtensionRows n a i) j := by
    ext i j
    change ((A.append (singleSite Q)).contractConfiguration i.2) i.1 j = _
    rw [contractConfiguration_append, singleSite_contract]
    change (A.contractConfiguration (fun k => i.2 (Fin.castAdd 1 k)) * Q (i.2 (Fin.natAdd n 0))) i.1 j =
      E ((i.1, fun k => i.2 (Fin.castAdd 1 k)), i.2 (Fin.natAdd n 0)) j
    unfold E
    rw [copyAlong_mul_entry, Matrix.mul_apply]
    rfl
  rw [he]
  have hE : TensorSqBounds E ((1 - 1 / 131072 : ℝ) ^ (n + 1)) ((1 + 1 / 131072 : ℝ) ^ (n + 1)) :=
    extend_canonical_environment n hA hQ
  exact hE.reindex_rows (leftExtensionRows n a)

theorem rightEnvironment_extend (B : TensorTrain n b c) (Q : Bool → Matrix (Fin a) (Fin b) ℂ)
    (hB : TensorSqBounds B.rightEnvironmentᴴ ((1 - 1 / 131072 : ℝ) ^ n) ((1 + 1 / 131072 : ℝ) ^ n))
    (hQ : ‖(rightSiteMatrix Q)ᴴ * rightSiteMatrix Q - 1‖ ≤ 1 / 131072) :
    TensorSqBounds ((singleSite Q).append B).rightEnvironmentᴴ
      ((1 - 1 / 131072 : ℝ) ^ (1 + n)) ((1 + 1 / 131072 : ℝ) ^ (1 + n)) := by
  let E : Matrix (((Fin n → Bool) × Fin c) × Bool) (Fin a) ℂ :=
    copyAlong (K := Bool) B.rightEnvironmentᴴ * rightSiteMatrix Q
  have he : ((singleSite Q).append B).rightEnvironmentᴴ = fun i j => E (rightExtensionRows n c i) j := by
    ext i j
    change (((singleSite Q).append B).contractConfiguration i.1)ᴴ i.2 j = _
    rw [contractConfiguration_append, singleSite_contract, Matrix.conjTranspose_mul]
    change ((B.contractConfiguration (fun k => i.1 (Fin.natAdd 1 k)))ᴴ *
        (Q (i.1 (Fin.castAdd n 0)))ᴴ) i.2 j =
      E ((fun k => i.1 (Fin.natAdd 1 k), i.2), i.1 (Fin.castAdd n 0)) j
    unfold E
    rw [copyAlong_mul_entry, Matrix.mul_apply]
    rfl
  rw [he]
  have hE : TensorSqBounds E ((1 - 1 / 131072 : ℝ) ^ (1 + n)) ((1 + 1 / 131072 : ℝ) ^ (1 + n)) := by
    rw [Nat.add_comm 1 n]
    exact extend_canonical_environment n hB hQ
  exact hE.reindex_rows (rightExtensionRows n c)

private def emptyLeftRows (a : ℕ) : (Fin a × (Fin 0 → Bool)) ≃ Fin a where
  toFun i := i.1
  invFun i := (i, Fin.elim0)
  left_inv _ := Prod.ext rfl (funext fun j => j.elim0)
  right_inv _ := rfl

theorem leftEnvironment_empty_bounds (a : ℕ) : TensorSqBounds (TensorTrain.empty a).leftEnvironment 1 1 := by
  exact TensorSqBounds.reindex_rows (emptyLeftRows a) tensorSqBounds_one

theorem rightEnvironment_empty_bounds (a : ℕ) : TensorSqBounds (TensorTrain.empty a).rightEnvironmentᴴ 1 1 := by
  have he : (TensorTrain.empty a).rightEnvironmentᴴ = fun i j =>
      (1 : Matrix (Fin a) (Fin a) ℂ) ((emptyLeftRows a) (i.2, i.1)) j := by
    ext i j
    change (starRingEnd ℂ) ((1 : Matrix (Fin a) (Fin a) ℂ) j i.2) = (1 : Matrix (Fin a) (Fin a) ℂ) i.2 j
    by_cases h : j = i.2 <;> simp [Matrix.one_apply, h, eq_comm]
  rw [he]
  exact TensorSqBounds.reindex_rows ((Equiv.prodComm _ _).trans (emptyLeftRows a)) tensorSqBounds_one

end PXPRevival.TensorTrain


open Matrix PXP
open scoped Classical Matrix.Norms.L2Operator

noncomputable section
namespace PXPRevival.TensorTrain

variable {n p a b c d : ℕ}

def rightSiteRows (Q : Bool → Matrix (Fin a) (Fin b) ℂ) : Matrix (Fin a) (Bool × Fin b) ℂ :=
  fun i j => Q j.1 i j.2

def twoSiteProduct (U : Bool → Matrix (Fin a) (Fin b) ℂ)
    (V : Bool → Matrix (Fin b) (Fin c) ℂ) : Matrix (Fin a × Bool) (Bool × Fin c) ℂ :=
  fun i j => (U i.2 * V j.1) i.1 j.2

theorem twoSiteProduct_eq_mul (U : Bool → Matrix (Fin a) (Fin b) ℂ)
    (V : Bool → Matrix (Fin b) (Fin c) ℂ) : twoSiteProduct U V = leftSiteMatrix U * rightSiteRows V := rfl

private theorem twoSiteContract (U : Bool → Matrix (Fin a) (Fin b) ℂ)
    (V : Bool → Matrix (Fin b) (Fin c) ℂ) (x : Configuration 2) :
    ((singleSite U).append (singleSite V)).contractConfiguration x = U (x 0) * V (x 1) := by
  rw [contractConfiguration_append, singleSite_contract, singleSite_contract]
  rfl

private def pairEntries (a c : ℕ) : ((Configuration 2 × Fin a) × Fin c) ≃ (Fin a × Bool) × (Bool × Fin c) where
  toFun z := ((z.1.2, z.1.1 0), (z.1.1 1, z.2))
  invFun z := ((Fin.append (fun _ : Fin 1 => z.1.2) (fun _ : Fin 1 => z.2.1), z.1.1), z.2.2)
  left_inv z := by
    refine Prod.ext (Prod.ext ?_ rfl) rfl
    funext i
    fin_cases i <;> rfl
  right_inv _ := rfl

theorem twoSiteResidual_frobeniusSq
    (U : Bool → Matrix (Fin a) (Fin b) ℂ) (V : Bool → Matrix (Fin b) (Fin c) ℂ)
    (Q : Bool → Matrix (Fin a) (Fin d) ℂ) (T : Bool → Matrix (Fin d) (Fin c) ℂ) :
    (∑ x : Configuration 2, frobeniusSq (((singleSite U).append (singleSite V)).contractConfiguration x -
      ((singleSite Q).append (singleSite T)).contractConfiguration x)) =
        frobeniusSq (twoSiteProduct U V - twoSiteProduct Q T) := by
  let f (z : (Fin a × Bool) × (Bool × Fin c)) : ℝ :=
    ‖twoSiteProduct U V z.1 z.2 - twoSiteProduct Q T z.1 z.2‖ ^ 2
  calc
    _ = ∑ z : (Configuration 2 × Fin a) × Fin c, f (pairEntries a c z) := by
      simp only [Fintype.sum_prod_type, twoSiteContract, frobeniusSq, Matrix.sub_apply, f, twoSiteProduct]
      rfl
    _ = ∑ z, f z := (pairEntries a c).sum_comp f
    _ = _ := by simp only [Fintype.sum_prod_type, frobeniusSq, Matrix.sub_apply, f]

theorem leftSiteMatrix_opNorm_le (Q : Bool → Matrix (Fin a) (Fin b) ℂ)
    (hQ : ‖(leftSiteMatrix Q)ᴴ * leftSiteMatrix Q - 1‖ ≤ 1 / 131072) :
    ‖leftSiteMatrix Q‖ ≤ 1001 / 1000 := by
  exact canonical_environment_opNorm_le (n := 1) (by decide)
    (by simpa only [pow_one] using tensorSqBounds_of_gram (leftSiteMatrix Q) _ hQ)

theorem rightSiteRows_opNorm_le (Q : Bool → Matrix (Fin a) (Fin b) ℂ)
    (hQ : ‖(rightSiteMatrix Q)ᴴ * rightSiteMatrix Q - 1‖ ≤ 1 / 131072) :
    ‖rightSiteRows Q‖ ≤ 1001 / 1000 := by
  have h := tensorSqBounds_of_gram (rightSiteMatrix Q) _ hQ
  have ht : TensorSqBounds (rightSiteRows Q)ᴴ (1 - 1 / 131072) (1 + 1 / 131072) :=
    h.reindex_rows (Equiv.prodComm Bool (Fin b))
  rw [← Matrix.l2_opNorm_conjTranspose]
  exact canonical_environment_opNorm_le (n := 1) (by decide) (by simpa only [pow_one] using ht)

private theorem twoSite_state_error (A : TensorTrain n 1 a) (B : TensorTrain p c 1)
    (U : Bool → Matrix (Fin a) (Fin b) ℂ) (V : Bool → Matrix (Fin b) (Fin c) ℂ)
    (Q : Bool → Matrix (Fin a) (Fin d) ℂ) (T : Bool → Matrix (Fin d) (Fin c) ℂ)
    (hn : n ≤ 73) (hp : p ≤ 73)
    (hA : TensorSqBounds A.leftEnvironment ((1 - 1 / 131072 : ℝ) ^ n) ((1 + 1 / 131072 : ℝ) ^ n))
    (hB : TensorSqBounds B.rightEnvironmentᴴ ((1 - 1 / 131072 : ℝ) ^ p) ((1 + 1 / 131072 : ℝ) ^ p))
    (err : ℝ) (herr : 0 ≤ err)
    (hlocal : frobeniusNorm (twoSiteProduct U V - twoSiteProduct Q T) ≤ (1001 / 1000 : ℝ) * err) :
    ‖((A.append ((singleSite U).append (singleSite V))).append B).state -
      ((A.append ((singleSite Q).append (singleSite T))).append B).state‖ ≤ (101 / 100 : ℝ) * err := by
  let D := twoSiteProduct U V - twoSiteProduct Q T
  have hAn := canonical_environment_opNorm_le hn hA
  have hBn := canonical_environment_opNorm_le hp hB
  rw [Matrix.l2_opNorm_conjTranspose] at hBn
  have htotal : (‖A.leftEnvironment‖ * ‖B.rightEnvironment‖) * frobeniusNorm D ≤ (101 / 100 : ℝ) * err := by
    calc
      _ ≤ ((1001 / 1000 : ℝ) * (1001 / 1000 : ℝ)) * ((1001 / 1000 : ℝ) * err) :=
        mul_le_mul (mul_le_mul hAn hBn (norm_nonneg _) (by norm_num)) hlocal
          (Real.sqrt_nonneg _) (by norm_num)
      _ = (1001 / 1000 : ℝ) ^ 3 * err := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) herr
  rw [state_append_three, state_append_three]
  apply le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (by norm_num) herr)
  refine (blockState_error_bound A B _ _).trans ?_
  rw [twoSiteResidual_frobeniusSq, ← show (frobeniusNorm D) ^ 2 = frobeniusSq D from
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _), ← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (Real.sqrt_nonneg _)) htotal 2

/-- The factorization and absorption residuals bound a move of the center to
the right, including the unchanged tensor train on either side. -/
theorem moveRight_state_error (A : TensorTrain n 1 a) (B : TensorTrain p c 1)
    (U : Bool → Matrix (Fin a) (Fin b) ℂ) (V : Bool → Matrix (Fin b) (Fin c) ℂ)
    (Q : Bool → Matrix (Fin a) (Fin d) ℂ) (R : Matrix (Fin d) (Fin b) ℂ)
    (T : Bool → Matrix (Fin d) (Fin c) ℂ)
    (hn : n ≤ 73) (hp : p ≤ 73)
    (hA : TensorSqBounds A.leftEnvironment ((1 - 1 / 131072 : ℝ) ^ n) ((1 + 1 / 131072 : ℝ) ^ n))
    (hB : TensorSqBounds B.rightEnvironmentᴴ ((1 - 1 / 131072 : ℝ) ^ p) ((1 + 1 / 131072 : ℝ) ^ p))
    (hV : ‖(rightSiteMatrix V)ᴴ * rightSiteMatrix V - 1‖ ≤ 1 / 131072)
    (hQ : ‖(leftSiteMatrix Q)ᴴ * leftSiteMatrix Q - 1‖ ≤ 1 / 131072)
    (e r : ℝ) (he : 0 ≤ e) (hr : 0 ≤ r)
    (hfactor : frobeniusNorm (leftSiteMatrix U - leftSiteMatrix Q * R) ≤ e)
    (habsorb : frobeniusNorm (R * rightSiteRows V - rightSiteRows T) ≤ r) :
    ‖((A.append ((singleSite U).append (singleSite V))).append B).state -
      ((A.append ((singleSite Q).append (singleSite T))).append B).state‖ ≤ (101 / 100 : ℝ) * (e + r) := by
  refine twoSite_state_error A B U V Q T hn hp hA hB (e + r) (add_nonneg he hr) ?_
  rw [twoSiteProduct_eq_mul, twoSiteProduct_eq_mul]
  refine (frobeniusNorm_absorb_error (leftSiteMatrix U) (rightSiteRows V) (leftSiteMatrix Q) R
    (rightSiteRows T)).trans ?_
  calc
    _ ≤ e * (1001 / 1000 : ℝ) + (1001 / 1000 : ℝ) * r :=
      add_le_add (mul_le_mul hfactor (rightSiteRows_opNorm_le V hV) (norm_nonneg _) he)
        (mul_le_mul (leftSiteMatrix_opNorm_le Q hQ) habsorb (Real.sqrt_nonneg _) (by norm_num))
    _ = _ := by ring

theorem moveLeft_state_error (A : TensorTrain n 1 a) (B : TensorTrain p c 1)
    (U : Bool → Matrix (Fin a) (Fin b) ℂ) (V : Bool → Matrix (Fin b) (Fin c) ℂ)
    (T : Bool → Matrix (Fin a) (Fin d) ℂ) (R : Matrix (Fin b) (Fin d) ℂ)
    (Q : Bool → Matrix (Fin d) (Fin c) ℂ)
    (hn : n ≤ 73) (hp : p ≤ 73)
    (hA : TensorSqBounds A.leftEnvironment ((1 - 1 / 131072 : ℝ) ^ n) ((1 + 1 / 131072 : ℝ) ^ n))
    (hB : TensorSqBounds B.rightEnvironmentᴴ ((1 - 1 / 131072 : ℝ) ^ p) ((1 + 1 / 131072 : ℝ) ^ p))
    (hU : ‖(leftSiteMatrix U)ᴴ * leftSiteMatrix U - 1‖ ≤ 1 / 131072)
    (hQ : ‖(rightSiteMatrix Q)ᴴ * rightSiteMatrix Q - 1‖ ≤ 1 / 131072)
    (e r : ℝ) (he : 0 ≤ e) (hr : 0 ≤ r)
    (hfactor : frobeniusNorm (rightSiteRows V - R * rightSiteRows Q) ≤ e)
    (habsorb : frobeniusNorm (leftSiteMatrix U * R - leftSiteMatrix T) ≤ r) :
    ‖((A.append ((singleSite U).append (singleSite V))).append B).state -
      ((A.append ((singleSite T).append (singleSite Q))).append B).state‖ ≤ (101 / 100 : ℝ) * (e + r) := by
  refine twoSite_state_error A B U V T Q hn hp hA hB (e + r) (add_nonneg he hr) ?_
  rw [twoSiteProduct_eq_mul, twoSiteProduct_eq_mul]
  let X := leftSiteMatrix U
  let Y := rightSiteRows V
  let Z := rightSiteRows Q
  let W := leftSiteMatrix T
  change frobeniusNorm (X * Y - W * Z) ≤ _
  calc
    _ ≤ frobeniusNorm (X * Y - X * (R * Z)) + frobeniusNorm (X * (R * Z) - W * Z) :=
      frobeniusNorm_sub_triangle _ _ _
    _ = frobeniusNorm (X * (Y - R * Z)) + frobeniusNorm ((X * R - W) * Z) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc X R Z]
    _ ≤ ‖X‖ * frobeniusNorm (Y - R * Z) + frobeniusNorm (X * R - W) * ‖Z‖ :=
      add_le_add (frobeniusNorm_mul_le_left _ _) (frobeniusNorm_mul_le_right _ _)
    _ ≤ (1001 / 1000 : ℝ) * e + r * (1001 / 1000 : ℝ) :=
      add_le_add (mul_le_mul (leftSiteMatrix_opNorm_le U hU) hfactor (Real.sqrt_nonneg _) (by norm_num))
        (mul_le_mul habsorb (rightSiteRows_opNorm_le Q hQ) (norm_nonneg _) hr)
    _ = _ := by ring

end PXPRevival.TensorTrain


namespace PXPRevival

private def shortGridDenominator : ℕ := 100 * 2 ^ 31 * 48 ^ 3

private def shortGridCredit (q : ℕ) : ℕ := 99 * q * 48 ^ 3

private def shortGridCost (k e : ℕ) : ℕ := 100 * e * 48 ^ 3 + 100 * 2 ^ 31 * 38 * k

/-- Check the squared projected amplitude against the short grid threshold
after subtracting the accumulated circuit error and the Strang error. -/
def checkShortGrid (k e q : ℕ) : Bool := decide
  (shortGridCost k e ≤ shortGridCredit q ∧
    shortGridDenominator ^ 2 ≤ 30 * (shortGridCredit q - shortGridCost k e) ^ 2)

def shortGridMargin (k e q : ℕ) : ℝ :=
  99 * (q : ℝ) / (100 * (dyadicScale : ℝ)) - (e : ℝ) / (dyadicScale : ℝ) -
    (k : ℝ) * 38 * (1 / 48 : ℝ) ^ 3

theorem checkShortGrid_sound (k e q : ℕ) (hcheck : checkShortGrid k e q = true) :
    0 ≤ shortGridMargin k e q ∧ 1 / 30 ≤ shortGridMargin k e q ^ 2 := by
  unfold checkShortGrid at hcheck
  obtain ⟨hle, hsq⟩ := of_decide_eq_true hcheck
  let credit := shortGridCredit q
  let cost := shortGridCost k e
  let denom := shortGridDenominator
  have hdenom : 0 < (denom : ℝ) := by norm_num [denom, shortGridDenominator]
  have heq : ((credit - cost : ℕ) : ℝ) / (denom : ℝ) = shortGridMargin k e q := by
    rw [Nat.cast_sub hle]
    simp only [denom, shortGridCredit, shortGridCost, shortGridDenominator, shortGridMargin,
      Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    norm_num [dyadicScale]
    ring
  have hs : (denom : ℝ) ^ 2 ≤ 30 * ((credit - cost : ℕ) : ℝ) ^ 2 := by exact_mod_cast hsq
  rw [← heq]
  refine ⟨div_nonneg (Nat.cast_nonneg _) hdenom.le, ?_⟩
  rw [div_pow, le_div_iff₀ (sq_pos_of_pos hdenom)]
  linarith only [hs]

end PXPRevival

namespace PXP

theorem short_grid_bound_of_certified_state (k e q : ℕ) (v : CutState 41)
    (hcheck : PXPRevival.checkShortGrid k e q = true)
    (herror : ‖v - cutSplitState 41 (1 / 48) k‖ ≤ (e : ℝ) / (PXPRevival.dyadicScale : ℝ))
    (hproj : 99 * (q : ℝ) / (100 * (PXPRevival.dyadicScale : ℝ)) ≤
      ‖WithLp.toLp 2 ((siteVacancy (20 : Site 41)).mulVec v)‖) :
    1 / 30 ≤ shortCutVacancy ((k : ℝ) / 48) := by
  obtain ⟨hpos, hsq⟩ := PXPRevival.checkShortGrid_sound k e q hcheck
  have hs := cutVacancyAt_sqrt_lower_of_state_error (by decide : 3 ≤ 41) (20 : Site 41)
    (1 / 48) (by norm_num) k v _ herror
  change ‖WithLp.toLp 2 ((siteVacancy (20 : Site 41)).mulVec v)‖ -
    (e : ℝ) / (PXPRevival.dyadicScale : ℝ) - (k : ℝ) * 38 * (1 / 48 : ℝ) ^ 3 ≤
      Real.sqrt (shortCutVacancy ((k : ℝ) * (1 / 48))) at hs
  rw [show (k : ℝ) * (1 / 48) = (k : ℝ) / 48 by ring] at hs
  have hmargin : PXPRevival.shortGridMargin k e q ≤ Real.sqrt (shortCutVacancy ((k : ℝ) / 48)) := by
    unfold PXPRevival.shortGridMargin
    linarith only [hproj, hs]
  have hnonneg : 0 ≤ shortCutVacancy ((k : ℝ) / 48) := by
    unfold shortCutVacancy
    rw [cutVacancyAt_eq_rotation_probability (by decide : 2 ≤ 41)]
    exact sq_nonneg _
  exact hsq.trans ((pow_le_pow_left₀ hpos hmargin 2).trans_eq (Real.sq_sqrt hnonneg))

end PXP


namespace PXPRevival

/-- Step index, accumulated state error in dyadic units, and lower bound on
the projected central tensor norm in the same units. -/
def shortGridNumbers : List (ℕ × ℕ × ℕ) := [
  (213, 7722740, 906770457),
  (214, 8060857, 876848552),
  (215, 8420121, 847555722),
  (216, 8803523, 819016028),
  (217, 9214212, 791365249),
  (218, 9655402, 764751541),
  (219, 10130486, 739335755),
  (220, 10642950, 715291231),
  (221, 11196426, 692802811),
  (222, 11794631, 672064859),
  (223, 12441466, 653277948),
  (224, 13140902, 636644057),
  (225, 13897029, 622360135),
  (226, 14714007, 610610180),
  (227, 15596010, 601556306),
  (228, 16547168, 595329524),
  (229, 17571455, 592021377),
  (230, 18672555, 591677470),
  (231, 19853848, 594294039),
  (232, 21118339, 599818054),
  (233, 22468513, 608150894),
  (234, 23906432, 619154987),
  (235, 25433796, 632662335),
  (236, 27052116, 648483868),
  (237, 28762822, 666418439),
  (238, 30567516, 686260780),
  (239, 32468255, 707807923),
  (240, 34467669, 730863994),
  (241, 36569097, 755243440),
  (242, 38776529, 780772991),
  (243, 41094410, 807292542),
  (244, 43527300, 834655284),
  (245, 46079388, 862727344),
  (246, 48753850, 891387042),
  (247, 51552136, 920524003),
  (248, 54473321, 950038161),
  (249, 57513265, 979838788),
  (250, 60663948, 1009843510),
  (251, 63912865, 1039977441),
  (252, 67242608, 1070172335),
  (253, 70631097, 1100365881),
  (254, 74052826, 1130501034),
  (255, 77481361, 1160525432),
  (256, 80893099, 1190390899),
  (257, 84271149, 1220053011),
  (258, 87608231, 1249470713),
  (259, 90907195, 1278606004),
  (260, 94179264, 1307423640),
  (261, 97440744, 1335890904),
  (262, 100709644, 1363977416),
  (263, 104003088, 1391654930),
  (264, 107335797, 1418897238),
  (265, 110719392, 1445679982),
  (266, 114162350, 1471980622),
  (267, 117670130, 1497778302),
  (268, 121245583, 1523053800),
  (269, 124889247, 1547789475),
  (270, 128599767, 1571969219),
  (271, 132374186, 1595578407),
  (272, 136208376, 1618603885),
  (273, 140097412, 1641033932),
  (274, 144035876, 1662858246),
  (275, 148018219, 1684067936),
  (276, 152039226, 1704655470),
  (277, 156094151, 1724614751),
  (278, 160179067, 1743941014),
  (279, 164291014, 1762630866),
  (280, 168428128, 1780682255),
  (281, 172589685, 1798094458),
  (282, 176776150, 1814868089),
  (283, 180989056, 1831005070),
  (284, 185231009, 1846508610),
  (285, 189505536, 1861383173),
  (286, 193817049, 1875634470),
  (287, 198170783, 1889269431),
  (288, 202572678, 1902296163),
  (289, 207029404, 1914723929),
  (290, 211548359, 1926563088),
  (291, 216137695, 1937825064),
  (292, 220806334, 1948522289),
  (293, 225564096, 1958668146),
  (294, 230421816, 1968276930),
  (295, 235391420, 1977363768),
  (296, 240486131, 1985944560),
  (297, 245720593, 1994035932),
  (298, 251111025, 2001655113),
  (299, 256675499, 2008819901),
  (300, 262434029, 2015548564),
  (301, 268408874, 2021859772),
  (302, 274624601, 2027772518)
]

theorem shortGridNumbers_valid :
    shortGridNumbers.all (fun (k, e, q) => checkShortGrid k e q) = true := by
  decide

theorem shortGridNumbers_indices : shortGridNumbers.map Prod.fst = (List.range 90).map (213 + ·) := by
  decide

end PXPRevival

namespace PXP

theorem short_grid_bound_of_checked_replay
    (replay : ∀ row ∈ PXPRevival.shortGridNumbers, ∃ v : CutState 41,
      ‖v - cutSplitState 41 (1 / 48) row.1‖ ≤ (row.2.1 : ℝ) / (PXPRevival.dyadicScale : ℝ) ∧
      99 * (row.2.2 : ℝ) / (100 * (PXPRevival.dyadicScale : ℝ)) ≤
        ‖WithLp.toLp 2 ((siteVacancy (20 : Site 41)).mulVec v)‖) :
    ∀ k : ℕ, 213 ≤ k → k ≤ 302 → 1 / 30 ≤ shortCutVacancy ((k : ℝ) / 48) := by
  intro k hlo hhi
  have hk : k ∈ PXPRevival.shortGridNumbers.map Prod.fst := by
    rw [PXPRevival.shortGridNumbers_indices, List.mem_map]
    exact ⟨k - 213, List.mem_range.mpr (by omega), by omega⟩
  obtain ⟨⟨step, error, size⟩, hmem, rfl⟩ := List.mem_map.mp hk
  have hcheck := List.all_eq_true.mp PXPRevival.shortGridNumbers_valid _ hmem
  obtain ⟨v, hv, hp⟩ := replay _ hmem
  exact short_grid_bound_of_certified_state step error size v hcheck hv hp

end PXP

#print axioms PXP.matrixConjugation_boundary_chain
#print axioms PXP.fullFlipTerm_siteVacancy_commutator_norm_le
#print axioms PXP.hPXP_local_perturbation_bound
#print axioms PXP.parent_neel_imaginary_comparison
#print axioms PXP.hPXP_neel_norm_pressure
#print axioms PXPRevival.spacing_of_finite_pressure
#print axioms PXPRevival.exp_norm_of_real_eigenspan
#print axioms PXP.tower_spacing_lower
#print axioms PXP.small_perturbation_revival_time_window
#print axioms PXP.sum_overlapping_local_norms_le
#print axioms PXP.omitted_bare_commutator_bound
#print axioms PXP.cut_parent_conjugation_diff_bound
#print axioms PXP.cut_vacancy_independent_of_ring
#print axioms PXP.finite_cut_vacancy_independent_of_ring
#print axioms PXP.pxp_fixed_range_obstruction_of_cut_bound
#print axioms PXP.cutVacancy_interval_of_grid
#print axioms PXP.cutVacancy_interval_of_coarse_grid
#print axioms PXP.cut_strang_iterate_error
#print axioms PXPRevival.rotation_scalar_errors
#print axioms PXPRevival.coarse_rotation_scalar_errors
#print axioms PXPRevival.short_rotation_scalar_errors
#print axioms PXP.local_rotation_entry
#print axioms PXP.cut_strang_rotation_apply
#print axioms PXP.cut_strang_sweep_apply
#print axioms PXP.local_rotation_real_update
#print axioms PXP.cutVacancy_eq_rotation_probability
#print axioms PXPRevival.l2_opNorm_le_sqrt_entrySquares
#print axioms PXPRevival.approx_isometry_norm_sq_bounds
#print axioms PXPRevival.frobeniusSq_sandwich_bound
#print axioms PXPRevival.canonical_environment_error_product
#print axioms PXP.cutVacancy_sqrt_lower_of_state_error
#print axioms PXP.cutVacancyAt_sqrt_lower_of_state_error
#print axioms PXP.cut_strang_iterate_error_at
#print axioms PXPRevival.radixDigit_product_eq_dot
#print axioms PXPRevival.extend_canonical_environment
#print axioms PXPRevival.frobeniusSq_sandwich_lower_bound
#print axioms PXPRevival.localBlockState_error_bound
#print axioms PXPRevival.localBlockState_norm_sq_lower
#print axioms PXPRevival.localBlockState_project_norm_sq
#print axioms PXPRevival.canonical_environment_joint_bounds
#print axioms PXPRevival.radixRectangle_middle_product
#print axioms PXPRevival.shifted_dot_recover
#print axioms PXPRevival.radixRectangle_signed_entry
#print axioms PXPRevival.frobeniusNorm_dyadic_residual
#print axioms PXPRevival.dyadic_gram_opNorm_le
#print axioms PXP.vacancy_supported_commutator_le
#print axioms PXP.matrixConjugation_agrees_on_sector
#print axioms PXP.fullFlipTerm_exchange_vacancy
#print axioms PXP.neighbor_vacancy_mul_flip
#print axioms PXP.projected_boundary_commutator_le
#print axioms PXP.matrixConjugation_projected_boundary_chain
#print axioms PXP.cut_boundary_flip_commutator_le
#print axioms PXPRevival.frobeniusNorm_absorb_error
#print axioms PXP.short_omitted_bare_commutator_bound
#print axioms PXP.short_cut_parent_conjugation_diff_bound
#print axioms PXP.pxp_fixed_range_obstruction_of_short_grid
#print axioms PXPRevival.TensorTrain.contractConfiguration_eq_localBlockState
#print axioms PXP.RotationTrace.error_bound
#print axioms PXP.cutSplitState_succ_sweep
#print axioms PXP.cut_strang_power_fused
#print axioms PXPRevival.shortGridNumbers_valid
#print axioms PXP.short_grid_bound_of_checked_replay
#print axioms PXPRevival.TensorTrain.state_replace_block_error
#print axioms PXPRevival.TensorTrain.rotationAction_blockState
#print axioms PXPRevival.TensorTrain.rotationAction_replace_block_error
#print axioms PXPRevival.TensorTrain.blockState_vacancy_norm_sq_lower
#print axioms PXPRevival.TensorTrain.leftEnvironment_extend
#print axioms PXPRevival.TensorTrain.rightEnvironment_extend
#print axioms PXPRevival.dyadic_complex_gram_opNorm_le
#print axioms PXPRevival.dyadic_complex_frobeniusSq_lower
#print axioms PXPRevival.canonical_environment_opNorm_le
#print axioms PXPRevival.TensorTrain.moveRight_state_error
#print axioms PXPRevival.TensorTrain.moveLeft_state_error
#print axioms PXPRevival.dyadic_complex_residual_le
#print axioms PXPRevival.TensorTrain.short_rotateBlock_coefficient_error
