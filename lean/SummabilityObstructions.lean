/-
  Module 5: SummabilityObstructions
  Exact multi-scale Cauchy summability criteria and obstructions:
  - Non-Oresme triadic divergence of 1/(k+1) ((F-SUM)) and exact 4^{-k} blocking rescue
  - Exact (F-SQRT) block-sequence l2-not-in-l1 obstruction (zero harmonic series)
  - Cauchy-Schwarz l1/l2 window ceiling and coupled multi-scale Cauchy criterion
  - Coherent block-mean invariance and locked 2-point mean realization
  - Coherent zigzag non-Cauchy witness refuting v1 Remark 9.1 for uncentered defects
  - Exact algebraic certificate refuting v1 Remark 5.3's inconsistent e^210 vs e^1668
    crossover exponents and quantifying the 2^p amplitude-halving penalty.
  Namespace: BlockedRGCauchy.
-/
import RangeSumAlgebra
import CoarseMarginalTower

namespace BlockedRGCauchy

/-! ### Non-Oresme Triadic Divergence of 1/(k+1) and 4^{-k} Blocking Rescue -/

theorem nat_cast_pos_rat' {n : Nat} (hn : 0 < n) : (0 : Rat) < (n : Rat) := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; decide
    · have h1 := ih (Nat.pos_of_ne_zero hk)
      have h2 : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by grind
      grind

theorem nat_cast_le_rat {a b : Nat} (hab : a ≤ b) : (a : Rat) ≤ (b : Rat) := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this; grind
  | succ k ih =>
    by_cases h : a ≤ k
    · have h1 := ih h
      have h2 : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by grind
      grind
    · have : a = k + 1 := by omega
      subst this; grind

theorem inv_le_inv_of_le {a b : Rat} (ha : 0 < a) (hab : a ≤ b) : 1 / b ≤ 1 / a := by
  have hb : 0 < b := by grind
  have h1 : (1 / b) * b = 1 := qmul_div_cancel (by grind)
  have hnonneg : 0 ≤ 1 / b := qdiv_nonneg (by grind) hb
  have hmul : (1 / b) * a ≤ (1 / b) * b := qmul_le_mul_left hnonneg hab
  rw [h1] at hmul
  have hdiv := qdiv_le_div_of_nonneg_denom ha hmul
  have hcancel : ((1 / b) * a) / a = 1 / b := by
    rw [Rat.div_def]
    have hinv := Rat.mul_inv_cancel a (by grind)
    calc ((1 / b) * a) * a⁻¹ = (1 / b) * (a * a⁻¹) := by grind
      _ = (1 / b) * 1 := by rw [hinv]
      _ = 1 / b := by grind
  rw [hcancel] at hdiv
  exact hdiv

/-- Headline 51: Non-Oresme triadic lower bound for asymptotic-freedom 1/(k+1) steps ((F-SUM)):
    for every `m >= 1`, the window `[m, 3m)` satisfies `sum_{t<2m} 1/(m + t + 1) >= 2/3`. -/
theorem triadic_reciprocal_block_lower (m : Nat) (hm : 0 < m) :
    (2 / 3 : Rat) ≤ rsum (2 * m) (fun t => 1 / ((m + t + 1 : Nat) : Rat)) := by
  have hterm : ∀ t, t < 2 * m → 1 / ((3 * m : Nat) : Rat) ≤ 1 / ((m + t + 1 : Nat) : Rat) := by
    intro t ht
    have hpos : (0 : Rat) < ((m + t + 1 : Nat) : Rat) := nat_cast_pos_rat' (by omega)
    have hle : ((m + t + 1 : Nat) : Rat) ≤ ((3 * m : Nat) : Rat) :=
      nat_cast_le_rat (by omega)
    exact inv_le_inv_of_le hpos hle
  have hsum : rsum (2 * m) (fun _ => 1 / ((3 * m : Nat) : Rat)) ≤
      rsum (2 * m) (fun t => 1 / ((m + t + 1 : Nat) : Rat)) := rsum_le_rsum hterm
  rw [rsum_const] at hsum
  have hmpos : (0 : Rat) < (m : Rat) := nat_cast_pos_rat' hm
  have hval : ((2 * m : Nat) : Rat) * (1 / ((3 * m : Nat) : Rat)) = 2 / 3 := by
    have h2m : ((2 * m : Nat) : Rat) = 2 * (m : Rat) := by grind
    have h3m : ((3 * m : Nat) : Rat) = 3 * (m : Rat) := by grind
    rw [h2m, h3m, Rat.div_def, Rat.div_def]
    have h3mne : (3 * (m : Rat)) ≠ 0 := by grind
    have hinv1 := Rat.mul_inv_cancel (3 * (m : Rat)) h3mne
    have hinv3 := Rat.mul_inv_cancel (3 : Rat) (by decide)
    have hmul : (2 * (m : Rat)) * (1 * (3 * (m : Rat))⁻¹) * (3 * (m : Rat)) =
        (2 * (3 : Rat)⁻¹) * (3 * (m : Rat)) := by
      calc (2 * (m : Rat)) * (1 * (3 * (m : Rat))⁻¹) * (3 * (m : Rat))
          = (2 * (m : Rat)) * ((3 * (m : Rat)) * (3 * (m : Rat))⁻¹) := by grind
        _ = (2 * (m : Rat)) * 1 := by rw [hinv1]
        _ = 2 * (1 * (m : Rat)) := by grind
        _ = 2 * ((3 * (3 : Rat)⁻¹) * (m : Rat)) := by rw [hinv3]
        _ = (2 * (3 : Rat)⁻¹) * (3 * (m : Rat)) := by grind
    have hcancel := congrArg (fun x => x * (3 * (m : Rat))⁻¹) hmul
    have hL : (2 * (m : Rat)) * (1 * (3 * (m : Rat))⁻¹) * (3 * (m : Rat)) * (3 * (m : Rat))⁻¹ =
        (2 * (m : Rat)) * (1 * (3 * (m : Rat))⁻¹) := by
      calc _ = (2 * (m : Rat)) * (1 * (3 * (m : Rat))⁻¹) * ((3 * (m : Rat)) * (3 * (m : Rat))⁻¹) := by grind
        _ = (2 * (m : Rat)) * (1 * (3 * (m : Rat))⁻¹) * 1 := by rw [hinv1]
        _ = _ := by grind
    have hR : (2 * (3 : Rat)⁻¹) * (3 * (m : Rat)) * (3 * (m : Rat))⁻¹ = 2 * (3 : Rat)⁻¹ := by
      calc _ = (2 * (3 : Rat)⁻¹) * ((3 * (m : Rat)) * (3 * (m : Rat))⁻¹) := by grind
        _ = (2 * (3 : Rat)⁻¹) * 1 := by rw [hinv1]
        _ = _ := by grind
    rw [hL, hR] at hcancel
    exact hcancel
  rw [hval] at hsum
  exact hsum

/-- Helper: integer power `3^n`. -/
def pow3 : Nat → Nat
  | 0 => 1
  | n + 1 => 3 * pow3 n

theorem pow3_pos : ∀ n : Nat, 0 < pow3 n
  | 0 => by simp only [pow3]; omega
  | n + 1 => by simp only [pow3]; have := pow3_pos n; omega

/-- Headline 52: Triadic iterated divergence of `sum_{k < 3^n} 1/(k+1) >= 1 + (2/3) * n`
    (independent of Oresme's dyadic grouping). -/
theorem triadic_iterated_divergence (n : Nat) :
    1 + (2 / 3 : Rat) * (n : Rat) ≤ rsum (pow3 n) (fun k => 1 / ((k + 1 : Nat) : Rat)) := by
  induction n with
  | zero =>
    simp only [pow3, rsum]
    have h1 : (1 : Rat) / ((0 + 1 : Nat) : Rat) = 1 := by
      rw [Rat.div_def]; grind
    rw [h1]; grind
  | succ j ih =>
    have hpow : pow3 (j + 1) = pow3 j + 2 * pow3 j := by simp only [pow3]; omega
    rw [hpow, rsum_split]
    have hblk := triadic_reciprocal_block_lower (pow3 j) (pow3_pos j)
    have hnat : ((j + 1 : Nat) : Rat) = (j : Rat) + 1 := by grind
    rw [hnat]
    grind

/-- Headline 53: Exact geometric blocking rescue of `(F-SUM)`:
    multiplying `1/(k+1)` by `4^{-k}` makes every partial sum strictly bounded by `4/3`. -/
theorem geometric_blocking_rescues_reciprocal (N : Nat) :
    rsum N (fun k => qpow (1 / 4 : Rat) k / ((k + 1 : Nat) : Rat)) ≤
      (4 / 3 : Rat) * (1 - qpow (1 / 4 : Rat) N) ∧
    (4 / 3 : Rat) * (1 - qpow (1 / 4 : Rat) N) < (4 / 3 : Rat) := by
  have hterm : ∀ k, k < N →
      qpow (1 / 4 : Rat) k / ((k + 1 : Nat) : Rat) ≤ qpow (1 / 4 : Rat) k := by
    intro k _
    have hge1 : (1 : Rat) ≤ ((k + 1 : Nat) : Rat) := nat_cast_le_rat (a := 1) (b := k + 1) (by omega)
    have hinv : 1 / ((k + 1 : Nat) : Rat) ≤ 1 / (1 : Rat) := inv_le_inv_of_le (by decide) hge1
    have hqnn : 0 ≤ qpow (1 / 4 : Rat) k := qpow_nonneg (x := (1 / 4 : Rat)) (by grind) k
    have hmul := qmul_le_mul_left hqnn hinv
    have hL : qpow (1 / 4 : Rat) k * (1 / ((k + 1 : Nat) : Rat)) =
        qpow (1 / 4 : Rat) k / ((k + 1 : Nat) : Rat) := by
      rw [Rat.div_def, Rat.div_def]; grind
    have hR : qpow (1 / 4 : Rat) k * (1 / (1 : Rat)) = qpow (1 / 4 : Rat) k := by
      rw [Rat.div_def]; grind
    rw [hL, hR] at hmul
    exact hmul
  have hsum : rsum N (fun k => qpow (1 / 4 : Rat) k / ((k + 1 : Nat) : Rat)) ≤
      rsum N (fun k => qpow (1 / 4 : Rat) k) := rsum_le_rsum hterm
  have hid := rsum_geom_identity (1 / 4 : Rat) N
  have hgeom : rsum N (fun k => qpow (1 / 4 : Rat) k) = (4 / 3 : Rat) * (1 - qpow (1 / 4 : Rat) N) := by
    grind
  have hpos : 0 < qpow (1 / 4 : Rat) N := qpow_pos (x := (1 / 4 : Rat)) (by grind) N
  rw [hgeom] at hsum
  exact ⟨hsum, by grind⟩

/-! ### Exact (F-SQRT) Block-Sequence Obstruction (l2 not in l1, zero harmonic series) -/

/-- Integer power `4^j`. -/
def pow4 : Nat → Nat
  | 0 => 1
  | j + 1 => 4 * pow4 j

/-- Block cumulative boundary `blockEnd n = sum_{j=1..n} 4^j`. -/
def blockEnd : Nat → Nat
  | 0 => 0
  | n + 1 => blockEnd n + pow4 (n + 1)

/-- Block index `blockOf i`: returns the unique `j >= 1` such that
    `blockEnd (j - 1) <= i < blockEnd j`. -/
def blockOfAux : Nat → Nat → Nat
  | 0, _ => 1
  | fuel + 1, i =>
    if i < blockEnd (fuel + 1) then
      if i < blockEnd fuel then blockOfAux fuel i else fuel + 1
    else fuel + 2

/-- Direct block-index lookup via structural descent on `i`. -/
def blockOf (i : Nat) : Nat :=
  blockOfAux (i + 1) i

/-- The `(F-SQRT)` block sequence: constant value `4^{-j}` on block `j` of length `4^j`. -/
def fsqrtSeq (i : Nat) : Rat :=
  qpow (1 / 4 : Rat) (blockOf i)

theorem pow4_ge_succ : ∀ j : Nat, j + 1 ≤ pow4 (j + 1)
  | 0 => by simp only [pow4]; omega
  | j + 1 => by
    have ih := pow4_ge_succ j
    change j + 1 + 1 ≤ 4 * pow4 (j + 1)
    omega

theorem blockEnd_ge : ∀ n : Nat, n ≤ blockEnd n
  | 0 => by simp only [blockEnd]; omega
  | n + 1 => by
    have ih := blockEnd_ge n
    have hp := pow4_ge_succ n
    simp only [blockEnd]; omega

theorem blockEnd_mono {a b : Nat} (hab : a ≤ b) : blockEnd a ≤ blockEnd b := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this; exact Nat.le_refl _
  | succ k ih =>
    by_cases h : a ≤ k
    · have h1 := ih h
      simp only [blockEnd]; omega
    · have : a = k + 1 := by omega
      subst this; exact Nat.le_refl _

theorem blockOfAux_eq {fuel i j : Nat} (hj : 1 ≤ j) (hjf : j ≤ fuel)
    (hlo : blockEnd (j - 1) ≤ i) (hhi : i < blockEnd j) :
    blockOfAux fuel i = j := by
  induction fuel with
  | zero => omega
  | succ f ih =>
    simp only [blockOfAux]
    have hlt_f1 : i < blockEnd (f + 1) := by
      have hm := blockEnd_mono hjf
      omega
    simp only [hlt_f1, ↓reduceIte]
    by_cases heq : j = f + 1
    · subst heq
      have hnot : ¬ (i < blockEnd f) := by
        simp only [Nat.add_sub_cancel] at hlo; omega
      simp only [hnot, ↓reduceIte]
    · have hjle : j ≤ f := by omega
      have hlt_f : i < blockEnd f := by
        have hm := blockEnd_mono hjle
        omega
      simp only [hlt_f, ↓reduceIte]
      exact ih hjle

theorem blockOf_in_block {j i : Nat} (hj : 1 ≤ j)
    (hlo : blockEnd (j - 1) ≤ i) (hhi : i < blockEnd j) :
    blockOf i = j := by
  unfold blockOf
  have hj_le : j ≤ i + 1 := by
    have hge := blockEnd_ge (j - 1)
    omega
  exact blockOfAux_eq hj hj_le hlo hhi

theorem qpow4_nat_mul_inv (j : Nat) :
    ((pow4 j : Nat) : Rat) * qpow (1 / 4 : Rat) j = 1 := by
  induction j with
  | zero => simp only [pow4, qpow]; grind
  | succ k ih =>
    simp only [pow4, qpow]
    have hnat : ((4 * pow4 k : Nat) : Rat) = 4 * ((pow4 k : Nat) : Rat) := by grind
    rw [hnat]
    calc (4 * ((pow4 k : Nat) : Rat)) * (qpow (1 / 4 : Rat) k * (1 / 4 : Rat))
        = (((pow4 k : Nat) : Rat) * qpow (1 / 4 : Rat) k) * (4 * (1 / 4 : Rat)) := by grind
      _ = 1 * (4 * (1 / 4 : Rat)) := by rw [ih]
      _ = 1 := by grind

/-- Headline 54: Exact `(F-SQRT)` block-sequence obstruction (`l2` not contained in `l1`):
    on the first `n` blocks (`blockEnd n` terms),
    `sum sigma_i = n` (unbounded!) while `sum sigma_i^2 = (1 - 4^{-n}) / 3 < 1/3` (uniformly bounded!).
    Proves `sum tau_k < inf` never implies `sum sqrt(tau_k) < inf` (zero harmonic series). -/
theorem fsqrt_block_sequence_sums (n : Nat) :
    rsum (blockEnd n) fsqrtSeq = (n : Rat) ∧
    rsum (blockEnd n) (fun i => fsqrtSeq i * fsqrtSeq i) = (1 - qpow (1 / 4 : Rat) n) / 3 ∧
    (1 - qpow (1 / 4 : Rat) n) / 3 < (1 / 3 : Rat) := by
  have hmain :
      rsum (blockEnd n) fsqrtSeq = (n : Rat) ∧
      rsum (blockEnd n) (fun i => fsqrtSeq i * fsqrtSeq i) = (1 - qpow (1 / 4 : Rat) n) / 3 := by
    induction n with
    | zero =>
      simp only [blockEnd, qpow, rsum]; constructor <;> grind
    | succ k ih =>
      simp only [blockEnd]
      rw [rsum_split, rsum_split, ih.1, ih.2]
      have hblk1 : rsum (pow4 (k + 1)) (fun t => fsqrtSeq (blockEnd k + t)) = 1 := by
        have hconst : rsum (pow4 (k + 1)) (fun t => fsqrtSeq (blockEnd k + t)) =
            rsum (pow4 (k + 1)) (fun _ => qpow (1 / 4 : Rat) (k + 1)) := by
          apply rsum_congr; intro t ht
          unfold fsqrtSeq
          have hbo : blockOf (blockEnd k + t) = k + 1 :=
            blockOf_in_block (by omega) (by simp) (by simp only [blockEnd]; omega)
          rw [hbo]
        rw [hconst, rsum_const]
        exact qpow4_nat_mul_inv (k + 1)
      have hblk2 : rsum (pow4 (k + 1)) (fun t => fsqrtSeq (blockEnd k + t) * fsqrtSeq (blockEnd k + t)) =
          qpow (1 / 4 : Rat) (k + 1) := by
        have hconst : rsum (pow4 (k + 1)) (fun t => fsqrtSeq (blockEnd k + t) * fsqrtSeq (blockEnd k + t)) =
            rsum (pow4 (k + 1)) (fun _ => qpow (1 / 4 : Rat) (k + 1) * qpow (1 / 4 : Rat) (k + 1)) := by
          apply rsum_congr; intro t ht
          unfold fsqrtSeq
          have hbo : blockOf (blockEnd k + t) = k + 1 :=
            blockOf_in_block (by omega) (by simp) (by simp only [blockEnd]; omega)
          rw [hbo]
        rw [hconst, rsum_const]
        have hm := qpow4_nat_mul_inv (k + 1)
        calc ((pow4 (k + 1) : Nat) : Rat) * (qpow (1 / 4 : Rat) (k + 1) * qpow (1 / 4 : Rat) (k + 1))
            = (((pow4 (k + 1) : Nat) : Rat) * qpow (1 / 4 : Rat) (k + 1)) * qpow (1 / 4 : Rat) (k + 1) := by grind
          _ = 1 * qpow (1 / 4 : Rat) (k + 1) := by rw [hm]
          _ = qpow (1 / 4 : Rat) (k + 1) := by grind
      rw [hblk1, hblk2, qpow_succ]
      have hnat : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by grind
      rw [hnat]
      constructor
      · grind
      · grind
  have hpos : 0 < qpow (1 / 4 : Rat) n := qpow_pos (x := (1 / 4 : Rat)) (by grind) n
  exact ⟨hmain.1, hmain.2, by grind⟩

theorem blockOf_mono {a b : Nat} (hab : a ≤ b) : blockOf a ≤ blockOf b := by
  have find_block : ∀ x : Nat, ∃ j : Nat, 1 ≤ j ∧ blockEnd (j - 1) ≤ x ∧ x < blockEnd j := by
    intro x
    have hlt : x < blockEnd (x + 1) := by have := blockEnd_ge (x + 1); omega
    suffices ∀ m, x < blockEnd m → ∃ j, 1 ≤ j ∧ blockEnd (j - 1) ≤ x ∧ x < blockEnd j from
      this (x + 1) hlt
    intro m
    induction m with
    | zero => simp only [blockEnd]; omega
    | succ k ih =>
      intro hkm
      by_cases h : x < blockEnd k
      · exact ih h
      · exact ⟨k + 1, by omega, by simp; omega, hkm⟩
  obtain ⟨ja, hja1, hjalo, hjahi⟩ := find_block a
  obtain ⟨jb, hjb1, hjblo, hjbhi⟩ := find_block b
  rw [blockOf_in_block hja1 hjalo hjahi, blockOf_in_block hjb1 hjblo hjbhi]
  by_cases hle : ja ≤ jb
  · exact hle
  · have hstep : jb ≤ ja - 1 := by omega
    have hm := blockEnd_mono hstep
    omega

/-- Headline 55: The `(F-SQRT)` witness sequence is strictly positive and nonincreasing. -/
theorem fsqrt_seq_pos_antitone (a b : Nat) (hab : a ≤ b) :
    0 < fsqrtSeq b ∧ fsqrtSeq b ≤ fsqrtSeq a := by
  unfold fsqrtSeq
  have hpos : 0 < qpow (1 / 4 : Rat) (blockOf b) := qpow_pos (x := (1 / 4 : Rat)) (by grind) _
  have hbm : blockOf a ≤ blockOf b := blockOf_mono hab
  have hdiff : blockOf b = blockOf a + (blockOf b - blockOf a) := by omega
  have hle : qpow (1 / 4 : Rat) (blockOf b) ≤ qpow (1 / 4 : Rat) (blockOf a) := by
    rw [hdiff, qpow_add]
    have h1 : qpow (1 / 4 : Rat) (blockOf b - blockOf a) ≤ 1 := by
      have := qpow_mono_base (x := (1 / 4 : Rat)) (y := 1) (by grind) (by grind) (blockOf b - blockOf a)
      rw [qpow_one] at this; exact this
    have hmul := qmul_le_mul_left (qpow_nonneg (x := (1 / 4 : Rat)) (by grind) (blockOf a)) h1
    grind
  exact ⟨hpos, hle⟩

/-- Headline 56: Finite-window Cauchy-Schwarz ceiling for `(F-SQRT)` remainders:
    if `sigma_i^2 <= tau_i`, then `(sum_{i<N} sigma_i)^2 <= N * sum_{i<N} tau_i`. -/
theorem cauchy_schwarz_l1_l2_ceiling (N : Nat) (sigma tau : Nat → Rat)
    (hsq : ∀ i, i < N → sigma i * sigma i ≤ tau i) :
    (rsum N sigma) * (rsum N sigma) ≤ (N : Rat) * rsum N tau := by
  have hcs := sq_rsum_le_nat_mul_rsum_sq N sigma
  have hle : rsum N (fun i => sigma i * sigma i) ≤ rsum N tau := rsum_le_rsum hsq
  have hmul := qmul_le_mul_left (by grind : (0 : Rat) ≤ (N : Rat)) hle
  grind

/-- Headline 57: Coupled multi-scale Cauchy summability criterion:
    if `|a_{k+1} - a_k| <= C1 * q^k + C2 * sigma_k` with `0 <= q < 1` and `C1, C2 >= 0`,
    then `|a_{m+r} - a_m| <= (C1 / (1 - q)) * q^m + C2 * sum_{t<r} sigma_{m+t}`. -/
theorem coupled_multiscale_cauchy_criterion (a sigma : Nat → Rat) (C1 C2 q : Rat)
    (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hstep : ∀ k, qabs (a (k + 1) - a k) ≤ C1 * qpow q k + C2 * sigma k) (m r : Nat) :
    qabs (a (m + r) - a m) ≤
      (C1 / (1 - q)) * qpow q m + C2 * rsum r (fun t => sigma (m + t)) := by
  have htel := abs_sub_le_rsum_steps m r a
  have hle : rsum r (fun t => qabs (a (m + t + 1) - a (m + t))) ≤
      rsum r (fun t => C1 * qpow q (m + t) + C2 * sigma (m + t)) :=
    rsum_le_rsum (fun t _ => hstep (m + t))
  rw [rsum_add] at hle
  have hgeom : rsum r (fun t => C1 * qpow q (m + t)) =
      (C1 * qpow q m) * rsum r (fun t => qpow q t) := by
    calc rsum r (fun t => C1 * qpow q (m + t))
        = rsum r (fun t => (C1 * qpow q m) * qpow q t) := by
          apply rsum_congr; intro t _; rw [qpow_add]; grind
      _ = (C1 * qpow q m) * rsum r (fun t => qpow q t) := rsum_scale_left r _ _
  have hrem : rsum r (fun t => C2 * sigma (m + t)) = C2 * rsum r (fun t => sigma (m + t)) :=
    rsum_scale_left r C2 (fun t => sigma (m + t))
  have hsum_le : rsum r (fun t => qpow q t) ≤ 1 / (1 - q) := by
    have hid := rsum_geom_identity q r
    have hnn := qpow_nonneg hq0 r
    have hpos : 0 < 1 - q := by grind
    have h1 : (1 - q) * rsum r (fun t => qpow q t) ≤ 1 := by grind
    have hdiv := qdiv_le_div_of_nonneg_denom hpos h1
    have hcancel : ((1 - q) * rsum r (fun t => qpow q t)) / (1 - q) =
        rsum r (fun t => qpow q t) := by
      rw [Rat.div_def]
      have hinv := Rat.mul_inv_cancel (1 - q) (by grind)
      calc _ = (1 - q) * (1 - q)⁻¹ * rsum r (fun t => qpow q t) := by grind
        _ = 1 * rsum r (fun t => qpow q t) := by rw [hinv]
        _ = rsum r (fun t => qpow q t) := by grind
    rw [hcancel] at hdiv; exact hdiv
  have hcoeff : 0 ≤ C1 * qpow q m := qmul_nonneg hC1 (qpow_nonneg hq0 m)
  have hmul := qmul_le_mul_left hcoeff hsum_le
  have hrhs : (C1 * qpow q m) * (1 / (1 - q)) = (C1 / (1 - q)) * qpow q m := by
    rw [Rat.div_def, Rat.div_def]; grind
  have _ := hC2
  rw [hgeom, hrem] at hle
  rw [hrhs] at hmul
  grind

/-! ### Coherent Block-Mean Invariance & Coherent Zigzag Refutation of v1 Remark 9.1 -/

/-- Headline 58: Coherent block-mean invariance (any measure, product or correlated):
    if every site observable `X_i` (`i < N`, `N >= 1`) has identical expectation `m`
    under `w`, then the block average `(1/N) * sum_{i<N} X_i` has expectation `m` identically. -/
theorem coherent_block_mean_invariance (M N : Nat) (hN : 0 < N)
    (w : Nat → Rat) (X : Nat → Nat → Rat) (m : Rat)
    (hmean : ∀ i, i < N → expect M w (X i) = m) :
    expect M w (fun cfg => (1 / (N : Rat)) * rsum N (fun i => X i cfg)) = m := by
  unfold expect
  have hNpos : (0 : Rat) < (N : Rat) := nat_cast_pos_rat' hN
  have hNne : (N : Rat) ≠ 0 := by grind
  calc rsum M (fun cfg => w cfg * ((1 / (N : Rat)) * rsum N (fun i => X i cfg)))
      = (1 / (N : Rat)) * rsum M (fun cfg => rsum N (fun i => w cfg * X i cfg)) := by
        rw [← rsum_scale_left]
        apply rsum_congr; intro cfg _
        rw [rsum_scale_left]; grind
    _ = (1 / (N : Rat)) * rsum N (fun i => rsum M (fun cfg => w cfg * X i cfg)) := by
        rw [rsum_swap]
    _ = (1 / (N : Rat)) * rsum N (fun _ => m) := by
        congr 1; apply rsum_congr; intro i hi; exact hmean i hi
    _ = (1 / (N : Rat)) * ((N : Rat) * m) := by rw [rsum_const]
    _ = m := by
        rw [Rat.div_def]
        have hinv := Rat.mul_inv_cancel (N : Rat) hNne
        calc (1 * (N : Rat)⁻¹) * ((N : Rat) * m)
            = ((N : Rat) * (N : Rat)⁻¹) * m := by grind
          _ = 1 * m := by rw [hinv]
          _ = m := by grind

/-- Headline 59: Locked 2-point probability measure realizes any mean `m in [-1, 1]`
    simultaneously at all `N` sites and for the block average `avg_N`. -/
theorem locked_two_point_realizes_mean (N : Nat) (hN : 0 < N) (m : Rat)
    (hm_lo : -1 ≤ m) (hm_hi : m ≤ 1) :
    let w : Nat → Rat := fun cfg => if cfg = 0 then (1 + m) / 2 else (1 - m) / 2
    let X : Nat → Nat → Rat := fun _ cfg => if cfg = 0 then 1 else -1
    (∀ cfg, cfg < 2 → 0 ≤ w cfg) ∧ rsum 2 w = 1 ∧
    expect 2 w (fun cfg => (1 / (N : Rat)) * rsum N (fun i => X i cfg)) = m := by
  intro w X
  have hnn : ∀ cfg, cfg < 2 → 0 ≤ w cfg := by
    intro cfg _; dsimp only [w]; split
    · exact qdiv_nonneg (by grind) (by decide)
    · exact qdiv_nonneg (by grind) (by decide)
  have hmass : rsum 2 w = 1 := by
    simp only [rsum, w]; simp; grind
  have hsite : ∀ i, i < N → expect 2 w (X i) = m := by
    intro i _; unfold expect; simp only [rsum, w, X]; simp; grind
  exact ⟨hnn, hmass, coherent_block_mean_invariance 2 N hN w X m hsite⟩

/-- Alternating sign `(-1)^j` as a rational. -/
def altSign : Nat → Rat
  | 0 => 1
  | j + 1 => -altSign j

theorem altSign_sq : ∀ j : Nat, altSign j * altSign j = 1
  | 0 => by simp only [altSign]; grind
  | j + 1 => by simp only [altSign]; have ih := altSign_sq j; grind

theorem qabs_altSign : ∀ j : Nat, qabs (altSign j) = 1
  | 0 => by simp only [altSign]; rw [qabs_of_nonneg (by grind)]
  | j + 1 => by simp only [altSign]; rw [qabs_neg, qabs_altSign j]

theorem altSign_even_odd : ∀ k : Nat, altSign (2 * k) = 1 ∧ altSign (2 * k + 1) = -1
  | 0 => by simp only [altSign]; constructor <;> grind
  | k + 1 => by
    have ih := altSign_even_odd k
    have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    have h3 : 2 * (k + 1) + 1 = ((2 * k + 1) + 1) + 1 := by omega
    constructor
    · rw [h2]; simp only [altSign]; rw [ih.1]; grind
    · rw [h3]; simp only [altSign]; rw [ih.1]; grind

/-- Coherent zigzag step sequence: on block `j >= 1` (length `4^j`),
    each step equals `altSign j / (2 * 4^j)`. -/
def zigzagStep (t : Nat) : Rat :=
  altSign (blockOf t) * (qpow (1 / 4 : Rat) (blockOf t) / 2)

/-- Cumulative coherent zigzag mean after `t` steps. -/
def zigzagMean (t : Nat) : Rat :=
  rsum t zigzagStep

theorem zigzagMean_blockEnd_step (n : Nat) :
    zigzagMean (blockEnd (n + 1)) - zigzagMean (blockEnd n) = altSign (n + 1) / 2 := by
  unfold zigzagMean
  simp only [blockEnd]
  rw [rsum_split]
  have hblk : rsum (pow4 (n + 1)) (fun s => zigzagStep (blockEnd n + s)) =
      altSign (n + 1) / 2 := by
    have hconst : rsum (pow4 (n + 1)) (fun s => zigzagStep (blockEnd n + s)) =
        rsum (pow4 (n + 1)) (fun _ => altSign (n + 1) * (qpow (1 / 4 : Rat) (n + 1) / 2)) := by
      apply rsum_congr; intro s hs
      unfold zigzagStep
      have hbo : blockOf (blockEnd n + s) = n + 1 :=
        blockOf_in_block (by omega) (by simp) (by simp only [blockEnd]; omega)
      rw [hbo]
    rw [hconst, rsum_const]
    have hm := qpow4_nat_mul_inv (n + 1)
    calc ((pow4 (n + 1) : Nat) : Rat) * (altSign (n + 1) * (qpow (1 / 4 : Rat) (n + 1) / 2))
        = (((pow4 (n + 1) : Nat) : Rat) * qpow (1 / 4 : Rat) (n + 1)) * (altSign (n + 1) / 2) := by
          rw [Rat.div_def, Rat.div_def]; grind
      _ = 1 * (altSign (n + 1) / 2) := by rw [hm]
      _ = altSign (n + 1) / 2 := by grind
  rw [hblk]; grind

/-- Headline 60: Exact alternation of coherent zigzag boundary means between `0` and `-1/2`. -/
theorem coherent_zigzag_boundary_alternation : ∀ n : Nat,
    zigzagMean (blockEnd (2 * n)) = 0 ∧
    zigzagMean (blockEnd (2 * n + 1)) = -(1 / 2 : Rat)
  | 0 => by
    have h0 : zigzagMean (blockEnd 0) = 0 := by simp only [zigzagMean, blockEnd, rsum]
    have h1 := zigzagMean_blockEnd_step 0
    have hs1 : altSign 1 = -1 := (altSign_even_odd 0).2
    rw [h0, hs1] at h1
    exact ⟨h0, by grind⟩
  | n + 1 => by
    have ih := coherent_zigzag_boundary_alternation n
    have h2 : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
    have h3 : 2 * (n + 1) + 1 = (2 * (n + 1)) + 1 := by omega
    have hstep1 := zigzagMean_blockEnd_step (2 * n + 1)
    have hs1 : altSign ((2 * n + 1) + 1) = 1 := by rw [← h2]; exact (altSign_even_odd (n + 1)).1
    rw [ih.2, hs1] at hstep1
    have heven : zigzagMean (blockEnd (2 * (n + 1))) = 0 := by rw [h2]; grind
    have hstep2 := zigzagMean_blockEnd_step (2 * (n + 1))
    have hs2 : altSign (2 * (n + 1) + 1) = -1 := (altSign_even_odd (n + 1)).2
    rw [heven, hs2] at hstep2
    exact ⟨heven, by grind⟩

/-- Headline 61: Coherent zigzag refutation of v1 Remark 9.1:
    the coherent step sequence `zigzagStep` has uniformly bounded step size `<= 1/8`
    and uniformly square-summable energy `sum Delta_t^2 = (1 - 4^{-n}) / 12 < 1/12`,
    yet its block-boundary means jump by `|m_{B_{n+1}} - m_{B_n}| = 1/2` forever (non-Cauchy!). -/
theorem coherent_zigzag_non_cauchy (n t : Nat) :
    qabs (zigzagStep t) ≤ (1 / 8 : Rat) ∧
    rsum (blockEnd n) (fun s => zigzagStep s * zigzagStep s) = (1 - qpow (1 / 4 : Rat) n) / 12 ∧
    qabs (zigzagMean (blockEnd (n + 1)) - zigzagMean (blockEnd n)) = (1 / 2 : Rat) := by
  have hstep_le : qabs (zigzagStep t) ≤ (1 / 8 : Rat) := by
    unfold zigzagStep
    rw [qabs_mul, qabs_altSign]
    have hbo1 : 1 ≤ blockOf t := by
      have h0 : blockOf 0 = 1 :=
        blockOf_in_block (by omega) (by simp only [Nat.sub_self, blockEnd]; omega)
          (by simp only [blockEnd, pow4]; omega)
      have hm := blockOf_mono (Nat.zero_le t)
      omega
    have hle4 : qpow (1 / 4 : Rat) (blockOf t) ≤ (1 / 4 : Rat) := by
      have hdiff : blockOf t = 1 + (blockOf t - 1) := by omega
      rw [hdiff, qpow_add]
      have h1 : qpow (1 / 4 : Rat) (blockOf t - 1) ≤ 1 := by
        have := qpow_mono_base (x := (1 / 4 : Rat)) (y := 1) (by grind) (by grind) (blockOf t - 1)
        rw [qpow_one] at this; exact this
      have hmul := qmul_le_mul_left (qpow_nonneg (x := (1 / 4 : Rat)) (by grind) 1) h1
      have hq1 : qpow (1 / 4 : Rat) 1 = 1 / 4 := by simp only [qpow]; grind
      rw [hq1] at hmul; grind
    have hnn : 0 ≤ qpow (1 / 4 : Rat) (blockOf t) / 2 :=
      qdiv_nonneg (qpow_nonneg (x := (1 / 4 : Rat)) (by grind) _) (by decide)
    rw [qabs_of_nonneg hnn]
    grind
  have hsq : rsum (blockEnd n) (fun s => zigzagStep s * zigzagStep s) =
      (1 - qpow (1 / 4 : Rat) n) / 12 := by
    have hcongr : rsum (blockEnd n) (fun s => zigzagStep s * zigzagStep s) =
        (1 / 4 : Rat) * rsum (blockEnd n) (fun s => fsqrtSeq s * fsqrtSeq s) := by
      rw [← rsum_scale_left]
      apply rsum_congr; intro s _
      unfold zigzagStep fsqrtSeq
      have hasq := altSign_sq (blockOf s)
      calc (altSign (blockOf s) * (qpow (1 / 4 : Rat) (blockOf s) / 2)) *
           (altSign (blockOf s) * (qpow (1 / 4 : Rat) (blockOf s) / 2))
          = (altSign (blockOf s) * altSign (blockOf s)) *
            ((qpow (1 / 4 : Rat) (blockOf s) / 2) * (qpow (1 / 4 : Rat) (blockOf s) / 2)) := by grind
        _ = 1 * ((qpow (1 / 4 : Rat) (blockOf s) / 2) * (qpow (1 / 4 : Rat) (blockOf s) / 2)) := by rw [hasq]
        _ = (1 / 4 : Rat) * (qpow (1 / 4 : Rat) (blockOf s) * qpow (1 / 4 : Rat) (blockOf s)) := by
            rw [Rat.div_def, Rat.div_def]; grind
    rw [hcongr, (fsqrt_block_sequence_sums n).2.1]
    grind
  have hjump : qabs (zigzagMean (blockEnd (n + 1)) - zigzagMean (blockEnd n)) = (1 / 2 : Rat) := by
    rw [zigzagMean_blockEnd_step n, Rat.div_def, qabs_mul, qabs_altSign]
    have hhalf : qabs ((2 : Rat)⁻¹) = 1 / 2 := by
      rw [qabs_of_nonneg (by grind), Rat.div_def]; grind
    rw [hhalf]; grind
  exact ⟨hstep_le, hsq, hjump⟩

/-! ### Exact Algebraic Certificate for v1 Remark 5.3 Crossover Erratum -/

/-- Headline 62: Exact algebraic refutation of v1 Remark 5.3's inconsistent crossover exponents:
    at `theta_0 = 11/10` (`1/(theta_0 - 1) = 10`) and `A_0 = 1`:
    (1) for every `eps >= 0`, `(2 * (1 + eps))^10 >= 1024 > 210` (refuting v1's `e^210`);
    (2) at `eps = 0`, the exact exponent is `1024` (not `1668`);
    (3) the hidden `eps` yielding `1668` is bracketed strictly in `(49/1000, 51/1000)`. -/
theorem v1_remark_5_3_exponent_refutation (eps : Rat) (heps : 0 ≤ eps) :
    qpow 2 10 = 1024 ∧
    (210 : Rat) < qpow (2 * (1 + eps)) 10 ∧
    qpow (2 * (1 + (49 / 1000 : Rat))) 10 < 1668 ∧
    (1668 : Rat) < qpow (2 * (1 + (51 / 1000 : Rat))) 10 := by
  have h1024 : qpow 2 10 = 1024 := by simp only [qpow]; grind
  have hmono : qpow 2 10 ≤ qpow (2 * (1 + eps)) 10 :=
    qpow_mono_base (x := 2) (y := 2 * (1 + eps)) (by grind) (by grind) 10
  have hgt210 : (210 : Rat) < qpow (2 * (1 + eps)) 10 := by grind
  have hlo : qpow (2 * (1 + (49 / 1000 : Rat))) 10 < 1668 := by
    simp only [qpow]; grind
  have hhi : (1668 : Rat) < qpow (2 * (1 + (51 / 1000 : Rat))) 10 := by
    simp only [qpow]; grind
  exact ⟨h1024, hgt210, hlo, hhi⟩

/-- Headline 63: Exact `(F-SQRT)` amplitude-halving penalty identity:
    replacing `A` by `A / 2` in `((1 + eps) / A)^p` multiplies the crossover exponent
    by exactly `2^p` (which equals `1024` at `p = 10`). -/
theorem fsqrt_amplitude_halving_penalty (x : Rat) (p : Nat) :
    qpow (2 * x) p = qpow 2 p * qpow x p ∧ qpow 2 10 = 1024 := by
  exact ⟨qpow_mul_base 2 x p, by simp only [qpow]; grind⟩

end BlockedRGCauchy
