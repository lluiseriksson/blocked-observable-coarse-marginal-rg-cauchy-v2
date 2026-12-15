/-
  Module 2: CoarseMarginalTower
  Exact pushforward calculus, l1 data processing, sharp centered oscillation
  expectation bounds, exact dual indicator-test characterization of l1 distance,
  and the finite multi-scale renormalization tower RG-Cauchy theorem.
  Namespace: BlockedRGCauchy.
-/
import RangeSumAlgebra

namespace BlockedRGCauchy

/-- Finite expectation of `f` under weight vector `w` on `{0, ..., n - 1}`. -/
def expect (n : Nat) (w f : Nat → Rat) : Rat :=
  rsum n (fun x => w x * f x)

/-- Pushforward (coarse marginal) of weights `w` on `{0, ..., n - 1}` under `Q`. -/
def push (n : Nat) (Q : Nat → Nat) (w : Nat → Rat) (y : Nat) : Rat :=
  rsum n (fun x => if Q x = y then w x else 0)

/-- Finite l1 distance between two weight vectors on `{0, ..., n - 1}`. -/
def l1dist (n : Nat) (u v : Nat → Rat) : Rat :=
  rsum n (fun x => qabs (u x - v x))

theorem l1dist_nonneg (n : Nat) (u v : Nat → Rat) : 0 ≤ l1dist n u v := by
  apply rsum_nonneg; intro i _; exact qabs_nonneg _

theorem l1dist_symm (n : Nat) (u v : Nat → Rat) : l1dist n u v = l1dist n v u := by
  unfold l1dist; apply rsum_congr; intro i _; exact qabs_sub_comm (u i) (v i)

theorem l1dist_triangle (n : Nat) (u v w : Nat → Rat) :
    l1dist n u w ≤ l1dist n u v + l1dist n v w := by
  unfold l1dist
  rw [← rsum_add]
  apply rsum_le_rsum
  intro i _; exact qabs_sub_le (u i) (v i) (w i)

/-- Headline 12: Exact RG identity (pushforward expectation = expectation of pullback). -/
theorem expect_push (n m : Nat) (Q : Nat → Nat) (w F : Nat → Rat)
    (hQ : ∀ x, x < n → Q x < m) :
    expect m (push n Q w) F = expect n w (fun x => F (Q x)) := by
  unfold expect push
  calc rsum m (fun y => rsum n (fun x => if Q x = y then w x else 0) * F y)
      = rsum m (fun y => rsum n (fun x => (if Q x = y then w x else 0) * F y)) := by
        apply rsum_congr; intro y _; exact (rsum_scale_right n (F y) _).symm
    _ = rsum n (fun x => rsum m (fun y => (if Q x = y then w x else 0) * F y)) :=
        rsum_swap m n _
    _ = rsum n (fun x => w x * F (Q x)) := by
        apply rsum_congr; intro x hx
        have hinner : rsum m (fun y => (if Q x = y then w x else 0) * F y) =
            rsum m (fun y => if Q x = y then w x * F (Q x) else 0) := by
          apply rsum_congr; intro y _
          by_cases h : Q x = y
          · subst h; simp
          · simp [h]
        rw [hinner]
        exact rsum_ite_eq m (Q x) (hQ x hx) (w x * F (Q x))

/-- Headline 13: Pushforward preserves total mass. -/
theorem push_mass (n m : Nat) (Q : Nat → Nat) (w : Nat → Rat)
    (hQ : ∀ x, x < n → Q x < m) :
    rsum m (push n Q w) = rsum n w := by
  have h := expect_push n m Q w (fun _ => 1) hQ
  unfold expect at h
  have h1 : rsum m (fun y => push n Q w y * 1) = rsum m (push n Q w) := by
    apply rsum_congr; intro y _; grind
  have h2 : rsum n (fun x => w x * 1) = rsum n w := by
    apply rsum_congr; intro x _; grind
  rw [h1, h2] at h; exact h

/-- Headline 14: Pushforward preserves nonnegativity. -/
theorem push_nonneg (n : Nat) (Q : Nat → Nat) (w : Nat → Rat)
    (hw : ∀ x, x < n → 0 ≤ w x) (y : Nat) :
    0 ≤ push n Q w y := by
  unfold push
  apply rsum_nonneg
  intro x hx
  split
  · exact hw x hx
  · grind

/-- Headline 15: Functoriality of pushforward under composition of blocking maps. -/
theorem push_comp (n m : Nat) (Q1 Q2 : Nat → Nat) (w : Nat → Rat)
    (hQ2 : ∀ x, x < n → Q2 x < m) (z : Nat) :
    push n (fun x => Q1 (Q2 x)) w z = push m Q1 (push n Q2 w) z := by
  unfold push
  calc rsum n (fun x => if Q1 (Q2 x) = z then w x else 0)
      = rsum n (fun x => rsum m (fun y =>
          if Q2 x = y then (if Q1 y = z then w x else 0) else 0)) := by
        apply rsum_congr; intro x hx
        have heq : rsum m (fun y => if Q2 x = y then (if Q1 y = z then w x else 0) else 0) =
            rsum m (fun y => if Q2 x = y then (if Q1 (Q2 x) = z then w x else 0) else 0) := by
          apply rsum_congr; intro y _
          by_cases h : Q2 x = y
          · subst h; simp
          · simp [h]
        rw [heq, rsum_ite_eq m (Q2 x) (hQ2 x hx)]
    _ = rsum m (fun y => rsum n (fun x =>
          if Q2 x = y then (if Q1 y = z then w x else 0) else 0)) :=
        rsum_swap n m _
    _ = rsum m (fun y => if Q1 y = z then rsum n (fun x => if Q2 x = y then w x else 0) else 0) := by
        apply rsum_congr; intro y _
        by_cases h : Q1 y = z
        · simp [h]
        · simp [h, rsum_zero_fn]

/-- Headline 16: l1 data-processing contraction under arbitrary deterministic blocking. -/
theorem push_l1_contraction (n m : Nat) (Q : Nat → Nat) (u v : Nat → Rat)
    (hQ : ∀ x, x < n → Q x < m) :
    l1dist m (push n Q u) (push n Q v) ≤ l1dist n u v := by
  unfold l1dist push
  have hstep : ∀ y, y < m →
      qabs (rsum n (fun x => if Q x = y then u x else 0) -
            rsum n (fun x => if Q x = y then v x else 0)) ≤
      rsum n (fun x => if Q x = y then qabs (u x - v x) else 0) := by
    intro y _
    have hdiff : rsum n (fun x => if Q x = y then u x else 0) -
        rsum n (fun x => if Q x = y then v x else 0) =
        rsum n (fun x => if Q x = y then u x - v x else 0) := by
      rw [← rsum_sub]; apply rsum_congr; intro x _
      split <;> grind
    rw [hdiff]
    have habs := rsum_abs_le n (fun x => if Q x = y then u x - v x else 0)
    have hcongr : rsum n (fun x => qabs (if Q x = y then u x - v x else 0)) =
        rsum n (fun x => if Q x = y then qabs (u x - v x) else 0) := by
      apply rsum_congr; intro x _
      split
      · rfl
      · exact qabs_zero
    rw [hcongr] at habs
    exact habs
  calc rsum m (fun y => qabs (rsum n (fun x => if Q x = y then u x else 0) -
                               rsum n (fun x => if Q x = y then v x else 0)))
      ≤ rsum m (fun y => rsum n (fun x => if Q x = y then qabs (u x - v x) else 0)) :=
        rsum_le_rsum hstep
    _ = rsum n (fun x => rsum m (fun y => if Q x = y then qabs (u x - v x) else 0)) :=
        rsum_swap m n _
    _ = rsum n (fun x => qabs (u x - v x)) := by
        apply rsum_congr; intro x hx
        exact rsum_ite_eq m (Q x) (hQ x hx) (qabs (u x - v x))

/-- Headline 17: Sharp centered-observable expectation bound `|E_u f - E_v f| <= M * ||u - v||_1`. -/
theorem expect_diff_le_centered_l1 (n : Nat) (u v f : Nat → Rat) (c M : Rat)
    (hmass : rsum n u = rsum n v)
    (hbound : ∀ x, x < n → qabs (f x - c) ≤ M) :
    qabs (expect n u f - expect n v f) ≤ M * l1dist n u v := by
  unfold expect l1dist
  have hshift : rsum n (fun x => u x * f x) - rsum n (fun x => v x * f x) =
      rsum n (fun x => (u x - v x) * (f x - c)) := by
    have hc : rsum n (fun x => (u x - v x) * c) = 0 := by
      rw [rsum_scale_right, rsum_sub, hmass]; grind
    have h1 : rsum n (fun x => u x * f x) - rsum n (fun x => v x * f x) =
        rsum n (fun x => (u x - v x) * f x) := by
      rw [← rsum_sub]; apply rsum_congr; intro x _; grind
    have h2 : rsum n (fun x => (u x - v x) * (f x - c)) =
        rsum n (fun x => (u x - v x) * f x) - rsum n (fun x => (u x - v x) * c) := by
      rw [← rsum_sub]; apply rsum_congr; intro x _; grind
    rw [h2, hc, h1]; grind
  rw [hshift]
  calc qabs (rsum n (fun x => (u x - v x) * (f x - c)))
      ≤ rsum n (fun x => qabs ((u x - v x) * (f x - c))) := rsum_abs_le n _
    _ = rsum n (fun x => qabs (u x - v x) * qabs (f x - c)) := by
        apply rsum_congr; intro x _; exact qabs_mul _ _
    _ ≤ rsum n (fun x => qabs (u x - v x) * M) := by
        apply rsum_le_rsum; intro x hx
        exact qmul_le_mul_left (qabs_nonneg _) (hbound x hx)
    _ = M * rsum n (fun x => qabs (u x - v x)) := by
        rw [rsum_scale_right]; grind

/-- Headline 18: Oscillation form `|E_u f - E_v f| <= ((hi - lo)/2) * ||u - v||_1`
    for any observable `lo <= f <= hi` (factor-2 sharpening for one-signed observables). -/
theorem expect_diff_le_half_osc_l1 (n : Nat) (u v f : Nat → Rat) (lo hi : Rat)
    (hmass : rsum n u = rsum n v)
    (hbound : ∀ x, x < n → lo ≤ f x ∧ f x ≤ hi) :
    qabs (expect n u f - expect n v f) ≤ ((hi - lo) / 2) * l1dist n u v := by
  apply expect_diff_le_centered_l1 n u v f ((lo + hi) / 2) ((hi - lo) / 2) hmass
  intro x hx
  have ⟨h1, h2⟩ := hbound x hx
  rw [qabs_le_iff]; constructor <;> grind

/-- Headline 19: Exact dual indicator characterization `||u - v||_1 = 2 (E_u 1_{u>=v} - E_v 1_{u>=v})`.
    Proves that uniform `[0,1]`-observable Cauchy summability is equivalent to l1-Cauchy marginals. -/
theorem l1_eq_two_indicator_test (n : Nat) (u v : Nat → Rat)
    (hmass : rsum n u = rsum n v) :
    let ind : Nat → Rat := fun x => if v x ≤ u x then 1 else 0
    l1dist n u v = 2 * (expect n u ind - expect n v ind) := by
  intro ind
  unfold l1dist expect
  have hpart := rsum_partition n (fun x => v x ≤ u x) (fun x => u x - v x)
  have hzero : rsum n (fun x => u x - v x) = 0 := by
    rw [rsum_sub, hmass]; grind
  rw [hzero] at hpart
  have hneg_sum : rsum n (fun x => if v x ≤ u x then 0 else u x - v x) =
      -rsum n (fun x => if v x ≤ u x then u x - v x else 0) := by grind
  have habs_part : rsum n (fun x => qabs (u x - v x)) =
      rsum n (fun x => if v x ≤ u x then u x - v x else 0) +
      rsum n (fun x => if v x ≤ u x then 0 else -(u x - v x)) := by
    rw [← rsum_add]
    apply rsum_congr; intro x _
    by_cases h : v x ≤ u x
    · simp only [h, ↓reduceIte]
      have hnn : 0 ≤ u x - v x := by grind
      rw [qabs_of_nonneg hnn]; grind
    · simp only [h, ↓reduceIte]
      have hnp : u x - v x ≤ 0 := by grind
      rw [qabs_of_nonpos hnp]; grind
  have hflip : rsum n (fun x => if v x ≤ u x then 0 else -(u x - v x)) =
      -rsum n (fun x => if v x ≤ u x then 0 else u x - v x) := by
    rw [← rsum_neg]; apply rsum_congr; intro x _
    split <;> grind
  have hind_eq : rsum n (fun x => u x * ind x) - rsum n (fun x => v x * ind x) =
      rsum n (fun x => if v x ≤ u x then u x - v x else 0) := by
    rw [← rsum_sub]; apply rsum_congr; intro x _
    dsimp only [ind]
    split <;> grind
  rw [habs_part, hflip, hneg_sum, hind_eq]; grind

/-- Headline 20: Sharp 2-point saturation witness for `expect_diff_le_half_osc_l1`
    (exact equality with `[0,1]` observable and `||u - v||_1 = 2p`). -/
theorem expect_diff_half_osc_sharp_witness (p : Rat) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    let u : Nat → Rat := fun x => if x = 0 then 1 else 0
    let v : Nat → Rat := fun x => if x = 0 then 1 - p else p
    let f : Nat → Rat := fun x => if x = 0 then 1 else 0
    (∀ x, x < 2 → 0 ≤ u x ∧ 0 ≤ v x) ∧ rsum 2 u = 1 ∧ rsum 2 v = 1 ∧
    l1dist 2 u v = 2 * p ∧
    qabs (expect 2 u f - expect 2 v f) = ((1 - 0) / 2) * l1dist 2 u v := by
  intro u v f
  have hu : rsum 2 u = 1 := by simp [rsum, u]; grind
  have hv : rsum 2 v = 1 := by simp [rsum, v]; grind
  have hl1 : l1dist 2 u v = 2 * p := by
    simp only [l1dist, rsum, u, v]
    have h0 : qabs (1 - (1 - p)) = p := by
      have : (1 : Rat) - (1 - p) = p := by grind
      rw [this, qabs_of_nonneg hp0]
    have h1 : qabs (0 - p) = p := by
      have : (0 : Rat) - p = -p := by grind
      rw [this, qabs_neg, qabs_of_nonneg hp0]
    grind
  have hexp : qabs (expect 2 u f - expect 2 v f) = p := by
    simp only [expect, rsum, u, v, f]; simp
    have hval : (0 + 1 + 0) - (0 + (1 - p) + 0) = p := by grind
    rw [hval, qabs_of_nonneg hp0]
  have hnn : ∀ x, x < 2 → 0 ≤ u x ∧ 0 ≤ v x := by
    intro x hx; dsimp only [u, v]; split <;> constructor <;> grind
  refine ⟨hnn, hu, hv, hl1, ?_⟩
  rw [hexp, hl1]; grind

/-! ### Finite Multi-Scale Renormalization Tower -/

/-- A finite multi-scale lattice renormalization tower indexed by scale `k : Nat`.
    `size k` is the finite configuration cardinality at scale `k`,
    `meas k` is the weight function on `{0, ..., size k - 1}`,
    `blk k` maps fine configurations at scale `k + 1` into coarse configurations at scale `k`. -/
structure RGTower where
  size : Nat → Nat
  meas : Nat → (Nat → Rat)
  blk : Nat → (Nat → Nat)
  blk_lt : ∀ k x, x < size (k + 1) → blk k x < size k
  meas_mass : ∀ k, rsum (size k) (meas k) = 1

/-- Iterated blocking map from scale `j + d` down to fixed physical scale `j`. -/
def RGTower.down (T : RGTower) (j : Nat) : Nat → Nat → Nat
  | 0, x => x
  | d + 1, x => T.down j d (T.blk (j + d) x)

theorem RGTower.down_lt (T : RGTower) (j : Nat) :
    ∀ d x, x < T.size (j + d) → T.down j d x < T.size j
  | 0, x, hx => hx
  | d + 1, x, hx => by
    apply T.down_lt j d (T.blk (j + d) x)
    exact T.blk_lt (j + d) x hx

/-- Coarse marginal at fixed physical scale `j` induced by scale `j + d`. -/
def RGTower.coarseMarginal (T : RGTower) (j d : Nat) : Nat → Rat :=
  push (T.size (j + d)) (T.down j d) (T.meas (j + d))

/-- One-step coarse-marginal matching discrepancy at scale `k`:
    `delta_k = || (blk k)_* meas_{k+1} - meas_k ||_1`. -/
def RGTower.stepDiscrepancy (T : RGTower) (k : Nat) : Rat :=
  l1dist (T.size k) (push (T.size (k + 1)) (T.blk k) (T.meas (k + 1))) (T.meas k)

theorem RGTower.coarseMarginal_mass (T : RGTower) (j d : Nat) :
    rsum (T.size j) (T.coarseMarginal j d) = 1 := by
  unfold coarseMarginal
  rw [push_mass (T.size (j + d)) (T.size j) (T.down j d) (T.meas (j + d)) (T.down_lt j d)]
  exact T.meas_mass (j + d)

/-- Headline 21: One-step coarse-marginal contraction bound
    `||nu_{j, j+d+1} - nu_{j, j+d}||_1 <= delta_{j+d}`. -/
theorem RGTower.coarseMarginal_step_le (T : RGTower) (j d : Nat) :
    l1dist (T.size j) (T.coarseMarginal j (d + 1)) (T.coarseMarginal j d) ≤
      T.stepDiscrepancy (j + d) := by
  unfold coarseMarginal stepDiscrepancy
  have hfun : push (T.size (j + (d + 1))) (T.down j (d + 1)) (T.meas (j + (d + 1))) =
      push (T.size (j + d)) (T.down j d)
        (push (T.size (j + d + 1)) (T.blk (j + d)) (T.meas (j + d + 1))) := by
    funext z
    exact push_comp (T.size (j + d + 1)) (T.size (j + d))
      (T.down j d) (T.blk (j + d)) (T.meas (j + d + 1)) (T.blk_lt (j + d)) z
  rw [hfun]
  exact push_l1_contraction (T.size (j + d)) (T.size j) (T.down j d)
    (push (T.size (j + d + 1)) (T.blk (j + d)) (T.meas (j + d + 1)))
    (T.meas (j + d))
    (T.down_lt j d)

/-- Headline 22: Multi-scale coarse-marginal telescoping l1 Cauchy bound. -/
theorem RGTower.coarseMarginal_telescope_l1 (T : RGTower) (j d r : Nat) :
    l1dist (T.size j) (T.coarseMarginal j (d + r)) (T.coarseMarginal j d) ≤
      rsum r (fun t => T.stepDiscrepancy (j + d + t)) := by
  induction r with
  | zero =>
    simp only [Nat.add_zero, rsum, l1dist]
    have h0 : rsum (T.size j) (fun x => qabs (T.coarseMarginal j d x - T.coarseMarginal j d x)) = 0 := by
      rw [rsum_congr (g := fun _ => 0)]
      · exact rsum_zero_fn _
      · intro x _; have : T.coarseMarginal j d x - T.coarseMarginal j d x = 0 := by grind
        rw [this, qabs_zero]
    grind
  | succ k ih =>
    rw [rsum_succ]
    have htri := l1dist_triangle (T.size j)
      (T.coarseMarginal j (d + (k + 1)))
      (T.coarseMarginal j (d + k))
      (T.coarseMarginal j d)
    have hstep := T.coarseMarginal_step_le j (d + k)
    have hidx1 : d + (k + 1) = (d + k) + 1 := by omega
    have hidx2 : j + (d + k) = j + d + k := by omega
    rw [hidx1] at htri
    rw [hidx2] at hstep
    grind

/-- Headline 23: Blocked-observable RG-Cauchy theorem for any bounded observable `F`
    with `lo <= F <= hi` at fixed physical scale `j`. -/
theorem RGTower.blocked_observable_cauchy (T : RGTower) (j d r : Nat) (F : Nat → Rat)
    (lo hi : Rat) (hF : ∀ y, y < T.size j → lo ≤ F y ∧ F y ≤ hi) :
    qabs (expect (T.size (j + (d + r))) (T.meas (j + (d + r))) (fun x => F (T.down j (d + r) x)) -
          expect (T.size (j + d)) (T.meas (j + d)) (fun x => F (T.down j d x))) ≤
      ((hi - lo) / 2) * rsum r (fun t => T.stepDiscrepancy (j + d + t)) := by
  have he1 := expect_push (T.size (j + (d + r))) (T.size j) (T.down j (d + r))
    (T.meas (j + (d + r))) F (T.down_lt j (d + r))
  have he2 := expect_push (T.size (j + d)) (T.size j) (T.down j d)
    (T.meas (j + d)) F (T.down_lt j d)
  rw [← he1, ← he2]
  change qabs (expect (T.size j) (T.coarseMarginal j (d + r)) F - expect (T.size j) (T.coarseMarginal j d) F) ≤ _
  have hmass : rsum (T.size j) (T.coarseMarginal j (d + r)) = rsum (T.size j) (T.coarseMarginal j d) := by
    rw [T.coarseMarginal_mass j (d + r), T.coarseMarginal_mass j d]
  have h1 := expect_diff_le_half_osc_l1 (T.size j)
    (T.coarseMarginal j (d + r)) (T.coarseMarginal j d) F lo hi hmass hF
  have h2 := T.coarseMarginal_telescope_l1 j d r
  have hpos : 0 < T.size j := by
    by_cases hsz : T.size j = 0
    · have hm := T.meas_mass j
      rw [hsz, rsum_zero] at hm
      exact absurd hm (by grind)
    · exact Nat.pos_of_ne_zero hsz
  have h0 := hF 0 hpos
  have hosc : 0 ≤ (hi - lo) / 2 := qdiv_nonneg (by grind) (by decide)
  have hmul := qmul_le_mul_left hosc h2
  grind

/-- Headline 24: Coupled geometric + remainder RG-Cauchy tail bound:
    if `delta_k <= A * (1/4)^k + sigma_k` with `A >= 0`, then the tail from scale `m`
    satisfies `sum_{t<r} delta_{m+t} <= (4/3) * A * (1/4)^m + sum_{t<r} sigma_{m+t}`. -/
theorem coupled_geom_remainder_tail (delta sigma : Nat → Rat) (A : Rat) (hA : 0 ≤ A)
    (hbound : ∀ k, delta k ≤ A * qpow (1 / 4 : Rat) k + sigma k) (m r : Nat) :
    rsum r (fun t => delta (m + t)) ≤
      (4 / 3 : Rat) * A * qpow (1 / 4 : Rat) m + rsum r (fun t => sigma (m + t)) := by
  have hle : rsum r (fun t => delta (m + t)) ≤
      rsum r (fun t => A * qpow (1 / 4 : Rat) (m + t) + sigma (m + t)) :=
    rsum_le_rsum (fun t _ => hbound (m + t))
  rw [rsum_add] at hle
  have hgeom : rsum r (fun t => A * qpow (1 / 4 : Rat) (m + t)) =
      (A * qpow (1 / 4 : Rat) m) * rsum r (fun t => qpow (1 / 4 : Rat) t) := by
    calc rsum r (fun t => A * qpow (1 / 4 : Rat) (m + t))
        = rsum r (fun t => (A * qpow (1 / 4 : Rat) m) * qpow (1 / 4 : Rat) t) := by
          apply rsum_congr; intro t _
          rw [qpow_add]; grind
      _ = (A * qpow (1 / 4 : Rat) m) * rsum r (fun t => qpow (1 / 4 : Rat) t) :=
          rsum_scale_left r _ _
  have hsum : rsum r (fun t => qpow (1 / 4 : Rat) t) ≤ (4 / 3 : Rat) := by
    have hid := rsum_geom_identity (1 / 4 : Rat) r
    have hnn : 0 ≤ qpow (1 / 4 : Rat) r := qpow_nonneg (by grind) r
    grind
  have hcoeff : 0 ≤ A * qpow (1 / 4 : Rat) m :=
    qmul_nonneg hA (qpow_nonneg (by grind) m)
  have hmul := qmul_le_mul_left hcoeff hsum
  rw [hgeom] at hle
  grind

/-- Headline 25: Exact equivalence (converse direction) of uniform `[0,1]` blocked-observable
    Cauchy control and coarse-marginal l1 distance. -/
theorem RGTower.coarseMarginal_l1_attained_by_unit_observable (T : RGTower) (j a b : Nat) :
    ∃ F : Nat → Rat,
      (∀ y, y < T.size j → 0 ≤ F y ∧ F y ≤ 1) ∧
      l1dist (T.size j) (T.coarseMarginal j a) (T.coarseMarginal j b) =
        2 * (expect (T.size (j + a)) (T.meas (j + a)) (fun x => F (T.down j a x)) -
             expect (T.size (j + b)) (T.meas (j + b)) (fun x => F (T.down j b x))) := by
  let F : Nat → Rat := fun y => if T.coarseMarginal j b y ≤ T.coarseMarginal j a y then 1 else 0
  refine ⟨F, ?_, ?_⟩
  · intro y _; dsimp only [F]; split <;> constructor <;> grind
  · have hmass : rsum (T.size j) (T.coarseMarginal j a) = rsum (T.size j) (T.coarseMarginal j b) := by
      rw [T.coarseMarginal_mass j a, T.coarseMarginal_mass j b]
    have hl1 := l1_eq_two_indicator_test (T.size j) (T.coarseMarginal j a) (T.coarseMarginal j b) hmass
    have hea := expect_push (T.size (j + a)) (T.size j) (T.down j a) (T.meas (j + a)) F (T.down_lt j a)
    have heb := expect_push (T.size (j + b)) (T.size j) (T.down j b) (T.meas (j + b)) F (T.down_lt j b)
    rw [← hea, ← heb]
    exact hl1

end BlockedRGCauchy
