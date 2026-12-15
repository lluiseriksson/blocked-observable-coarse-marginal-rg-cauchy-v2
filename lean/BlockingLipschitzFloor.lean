/-
  Module 4: BlockingLipschitzFloor
  Algebraic obstructions to v1 Assumption 3.6 (H-LIP) and v1 Lemma 7.5:
  - Flat-preserving sup-Lipschitz floor K >= 1 (refuting K = 1/4 in unscaled metrics)
  - Metric-rescaling artifact K >= lambda_c / lambda_f
  - Iterated blocking flatness preservation (no (a_k/l)^2 decay)
  - Exact sup-Lipschitz constants for pair averaging (= 1) and abelian path product (= 2)
  - Nonlinear total-influence conservation sum_{i<n} I_i >= 1 and n * sum I_i^2 >= 1
  - Nonlinear coordinate-max and quadratic-observable obstructions
  - 4D Lemma 7.5 volume-factor blow-up (16^k * 4^-k = 4^k), l2-root exact cancellation
    (4^k * 4^-k = 1, sum = N), and exact phase boundary V * q < 1 vs V * q >= 1.
  Namespace: BlockedRGCauchy.
-/
import RangeSumAlgebra

namespace BlockedRGCauchy

/-- Maximum of two rationals. -/
def qmax (a b : Rat) : Rat :=
  if a ≤ b then b else a

theorem le_qmax_left (a b : Rat) : a ≤ qmax a b := by
  unfold qmax; split <;> grind

theorem le_qmax_right (a b : Rat) : b ≤ qmax a b := by
  unfold qmax; split <;> grind

theorem qmax_le {a b c : Rat} (ha : a ≤ c) (hb : b ≤ c) : qmax a b ≤ c := by
  unfold qmax; split <;> grind

/-- Finite maximum of `f 0, ..., f (n - 1)` (with default `0` for `n = 0`). -/
def rmax : Nat → (Nat → Rat) → Rat
  | 0, _ => 0
  | 1, f => f 0
  | n + 2, f => qmax (rmax (n + 1) f) (f (n + 1))

theorem le_rmax {n : Nat} (f : Nat → Rat) (i : Nat) (hi : i < n) :
    f i ≤ rmax n f := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      have : i = 0 := by omega
      subst this; unfold rmax; grind
    | succ m =>
      unfold rmax
      by_cases h : i = m + 1
      · subst h; exact le_qmax_right _ _
      · have hlt : i < m + 1 := by omega
        have h1 := ih hlt
        have h2 := le_qmax_left (rmax (m + 1) f) (f (m + 1))
        grind

theorem rmax_le {n : Nat} (hn : 0 < n) (f : Nat → Rat) (M : Rat)
    (h : ∀ i, i < n → f i ≤ M) :
    rmax n f ≤ M := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      unfold rmax; exact h 0 (by omega)
    | succ m =>
      unfold rmax
      apply qmax_le
      · exact ih (by omega) (fun i hi => h i (by omega))
      · exact h (m + 1) (by omega)

theorem rmax_const {n : Nat} (hn : 0 < n) (c : Rat) :
    rmax n (fun _ => c) = c := by
  have h1 : c ≤ rmax n (fun _ => c) := le_rmax (fun _ => c) 0 hn
  have h2 : rmax n (fun _ => c) ≤ c := rmax_le hn (fun _ => c) c (fun _ _ => by grind)
  grind

/-- Finite sup-norm distance on `{0, ..., n - 1}`. -/
def supDist (n : Nat) (u v : Nat → Rat) : Rat :=
  rmax n (fun i => qabs (u i - v i))

/-- Constant (flat) configuration taking value `c` everywhere. -/
def flatCfg (c : Rat) : Nat → Rat := fun _ => c

theorem supDist_flat (n : Nat) (hn : 0 < n) (a b : Rat) :
    supDist n (flatCfg a) (flatCfg b) = qabs (a - b) := by
  unfold supDist flatCfg
  exact rmax_const hn (qabs (a - b))

/-- A blocking map `Q` is flat-preserving on `{0, ..., m - 1}` if it maps every
    constant configuration `flatCfg c` to `flatCfg c` on `{0, ..., m - 1}`. -/
def FlatPreserving (m : Nat) (Q : (Nat → Rat) → (Nat → Rat)) : Prop :=
  ∀ c y, y < m → Q (flatCfg c) y = c

/-- Headline 38: Flat-preservation Lipschitz floor:
    any flat-preserving blocking map `Q` on `n >= 1`, `m >= 1` satisfying
    `supDist m (Q u) (Q v) <= K * supDist n u v` MUST satisfy `K >= 1`.
    Hence v1 Assumption 3.6 `(H-LIP)` with `K = 1/4` is impossible in unscaled metrics. -/
theorem flat_preserving_lip_ge_one (n m : Nat) (hn : 0 < n) (hm : 0 < m)
    (Q : (Nat → Rat) → (Nat → Rat)) (K : Rat)
    (hflat : FlatPreserving m Q)
    (hLip : ∀ u v, supDist m (Q u) (Q v) ≤ K * supDist n u v) :
    1 ≤ K := by
  have h := hLip (flatCfg 1) (flatCfg 0)
  have hL : supDist m (Q (flatCfg 1)) (Q (flatCfg 0)) = 1 := by
    unfold supDist
    have h1 : qabs (Q (flatCfg 1) 0 - Q (flatCfg 0) 0) ≤
        rmax m (fun y => qabs (Q (flatCfg 1) y - Q (flatCfg 0) y)) :=
      le_rmax (fun y => qabs (Q (flatCfg 1) y - Q (flatCfg 0) y)) 0 hm
    have h2 : rmax m (fun y => qabs (Q (flatCfg 1) y - Q (flatCfg 0) y)) ≤ 1 := by
      apply rmax_le hm _ 1
      intro y hy
      rw [hflat 1 y hy, hflat 0 y hy]
      have : (1 : Rat) - 0 = 1 := by grind
      rw [this, qabs_of_nonneg (by grind)]; grind
    rw [hflat 1 0 hm, hflat 0 0 hm] at h1
    have h10 : qabs ((1 : Rat) - 0) = 1 := by
      have : (1 : Rat) - 0 = 1 := by grind
      rw [this, qabs_of_nonneg (by grind)]
    rw [h10] at h1
    grind
  have hR : supDist n (flatCfg 1) (flatCfg 0) = 1 := by
    rw [supDist_flat n hn 1 0]
    have : (1 : Rat) - 0 = 1 := by grind
    rw [this, qabs_of_nonneg (by grind)]
  rw [hL, hR] at h
  grind

/-- Headline 39: Metric-rescaling artifact theorem:
    under fine scale `lamF > 0` and coarse scale `lamC > 0`, any flat-preserving `Q`
    with `lamC * supDist m (Q u) (Q v) <= K * (lamF * supDist n u v)` satisfies
    `lamC / lamF <= K`. Apparent `1/4` contraction is purely a metric-units convention. -/
theorem scaled_metric_lip_floor (n m : Nat) (hn : 0 < n) (hm : 0 < m)
    (Q : (Nat → Rat) → (Nat → Rat)) (lamF lamC K : Rat) (hF : 0 < lamF)
    (hflat : FlatPreserving m Q)
    (hLip : ∀ u v, lamC * supDist m (Q u) (Q v) ≤ K * (lamF * supDist n u v)) :
    lamC / lamF ≤ K := by
  have h := hLip (flatCfg 1) (flatCfg 0)
  have hL : supDist m (Q (flatCfg 1)) (Q (flatCfg 0)) = 1 := by
    unfold supDist
    have h1 : qabs (Q (flatCfg 1) 0 - Q (flatCfg 0) 0) ≤
        rmax m (fun y => qabs (Q (flatCfg 1) y - Q (flatCfg 0) y)) :=
      le_rmax (fun y => qabs (Q (flatCfg 1) y - Q (flatCfg 0) y)) 0 hm
    have h2 : rmax m (fun y => qabs (Q (flatCfg 1) y - Q (flatCfg 0) y)) ≤ 1 := by
      apply rmax_le hm _ 1
      intro y hy
      rw [hflat 1 y hy, hflat 0 y hy]
      have : (1 : Rat) - 0 = 1 := by grind
      rw [this, qabs_of_nonneg (by grind)]; grind
    rw [hflat 1 0 hm, hflat 0 0 hm] at h1
    have h10 : qabs ((1 : Rat) - 0) = 1 := by
      have : (1 : Rat) - 0 = 1 := by grind
      rw [this, qabs_of_nonneg (by grind)]
    rw [h10] at h1
    grind
  have hR : supDist n (flatCfg 1) (flatCfg 0) = 1 := by
    rw [supDist_flat n hn 1 0]
    have : (1 : Rat) - 0 = 1 := by grind
    rw [this, qabs_of_nonneg (by grind)]
  rw [hL, hR] at h
  have hdiv := qdiv_le_div_of_nonneg_denom hF (by grind : lamC ≤ K * lamF)
  have hcancel : (K * lamF) / lamF = K := by
    rw [Rat.div_def]
    have hinv := Rat.mul_inv_cancel lamF (by grind)
    calc (K * lamF) * lamF⁻¹ = K * (lamF * lamF⁻¹) := by grind
      _ = K * 1 := by rw [hinv]
      _ = K := by grind
  rw [hcancel] at hdiv
  exact hdiv

/-- Iterate a blocking operator `k` times. -/
def iterOp (Q : (Nat → Rat) → (Nat → Rat)) : Nat → (Nat → Rat) → (Nat → Rat)
  | 0, u => u
  | k + 1, u => Q (iterOp Q k u)

theorem iterOp_flat_preserving (Q : (Nat → Rat) → (Nat → Rat))
    (hflat : ∀ c, Q (flatCfg c) = flatCfg c) (c : Rat) :
    ∀ k : Nat, iterOp Q k (flatCfg c) = flatCfg c
  | 0 => rfl
  | k + 1 => by simp only [iterOp, iterOp_flat_preserving Q hflat c k, hflat]

/-- Headline 40: Iterated blocking flatness floor:
    for ANY depth `k`, composing a flat-preserving blocking operator `k` times
    with an observable `F` gives `|F(Q^k(flat a)) - F(Q^k(flat b))| = |F(flat a) - F(flat b)|`,
    so `Lip_inf(F ∘ Q^k) >= |F(flat a) - F(flat b)| / |a - b|` (zero depth decay!). -/
theorem iterated_blocking_flat_floor (n k : Nat) (hn : 0 < n)
    (Q : (Nat → Rat) → (Nat → Rat)) (F : (Nat → Rat) → Rat) (L a b : Rat)
    (hflat : ∀ c, Q (flatCfg c) = flatCfg c)
    (hLip : ∀ u v, qabs (F (iterOp Q k u) - F (iterOp Q k v)) ≤ L * supDist n u v) :
    qabs (F (flatCfg a) - F (flatCfg b)) ≤ L * qabs (a - b) := by
  have h := hLip (flatCfg a) (flatCfg b)
  rw [iterOp_flat_preserving Q hflat a k, iterOp_flat_preserving Q hflat b k,
      supDist_flat n hn a b] at h
  exact h

/-- Pair-averaging blocking map `Q_avg u j = (u (2j) + u (2j + 1)) / 2`. -/
def pairAvg (u : Nat → Rat) (j : Nat) : Rat :=
  (u (2 * j) + u (2 * j + 1)) / 2

/-- Headline 41: Pair averaging has exact sup-Lipschitz constant `1`
    (upper bound `<= 1` and exact equality on constant configs). -/
theorem pair_average_sup_lip_exact (m : Nat) (hm : 0 < m) :
    (∀ u v, supDist m (pairAvg u) (pairAvg v) ≤ 1 * supDist (2 * m) u v) ∧
    supDist m (pairAvg (flatCfg 1)) (pairAvg (flatCfg 0)) = 1 * supDist (2 * m) (flatCfg 1) (flatCfg 0) := by
  constructor
  · intro u v
    unfold supDist
    apply rmax_le hm
    intro j hj
    unfold pairAvg
    have hdiff : (u (2 * j) + u (2 * j + 1)) / 2 - (v (2 * j) + v (2 * j + 1)) / 2 =
        ((u (2 * j) - v (2 * j)) + (u (2 * j + 1) - v (2 * j + 1))) / 2 := by
      rw [Rat.div_def, Rat.div_def, Rat.div_def]; grind
    rw [hdiff, Rat.div_def, qabs_mul]
    have hhalf : qabs ((2 : Rat)⁻¹) = 1 / 2 := by
      rw [qabs_of_nonneg (by grind)]; rw [Rat.div_def]; grind
    rw [hhalf]
    have htri := qabs_add_le (u (2 * j) - v (2 * j)) (u (2 * j + 1) - v (2 * j + 1))
    have hle1 : qabs (u (2 * j) - v (2 * j)) ≤ rmax (2 * m) (fun i => qabs (u i - v i)) :=
      le_rmax (fun i => qabs (u i - v i)) (2 * j) (by omega)
    have hle2 : qabs (u (2 * j + 1) - v (2 * j + 1)) ≤ rmax (2 * m) (fun i => qabs (u i - v i)) :=
      le_rmax (fun i => qabs (u i - v i)) (2 * j + 1) (by omega)
    grind
  · have hflat : ∀ c, pairAvg (flatCfg c) = flatCfg c := by
      intro c; funext j; unfold pairAvg flatCfg; rw [Rat.div_def]; grind
    rw [hflat 1, hflat 0, supDist_flat m hm 1 0, supDist_flat (2 * m) (by omega) 1 0]; grind

/-- Abelian 2-link path-product blocking `Q_path u j = u (2j) + u (2j + 1)`. -/
def pathProd (u : Nat → Rat) (j : Nat) : Rat :=
  u (2 * j) + u (2 * j + 1)

/-- Headline 42: Abelian 2-link path product has exact sup-Lipschitz constant `2` (strict expansion!). -/
theorem abelian_path_product_sup_lip_exact (m : Nat) (hm : 0 < m) :
    (∀ u v, supDist m (pathProd u) (pathProd v) ≤ 2 * supDist (2 * m) u v) ∧
    supDist m (pathProd (flatCfg 1)) (pathProd (flatCfg 0)) = 2 * supDist (2 * m) (flatCfg 1) (flatCfg 0) := by
  constructor
  · intro u v
    unfold supDist
    apply rmax_le hm
    intro j hj
    unfold pathProd
    have hdiff : (u (2 * j) + u (2 * j + 1)) - (v (2 * j) + v (2 * j + 1)) =
        (u (2 * j) - v (2 * j)) + (u (2 * j + 1) - v (2 * j + 1)) := by grind
    rw [hdiff]
    have htri := qabs_add_le (u (2 * j) - v (2 * j)) (u (2 * j + 1) - v (2 * j + 1))
    have hle1 : qabs (u (2 * j) - v (2 * j)) ≤ rmax (2 * m) (fun i => qabs (u i - v i)) :=
      le_rmax (fun i => qabs (u i - v i)) (2 * j) (by omega)
    have hle2 : qabs (u (2 * j + 1) - v (2 * j + 1)) ≤ rmax (2 * m) (fun i => qabs (u i - v i)) :=
      le_rmax (fun i => qabs (u i - v i)) (2 * j + 1) (by omega)
    grind
  · have hflat : ∀ c, pathProd (flatCfg c) = flatCfg (2 * c) := by
      intro c; funext j; unfold pathProd flatCfg; grind
    rw [hflat 1, hflat 0, supDist_flat m hm (2 * 1) (2 * 0), supDist_flat (2 * m) (by omega) 1 0]
    have h1 : qabs ((2 : Rat) * 1 - 2 * 0) = 2 := by
      have : (2 : Rat) * 1 - 2 * 0 = 2 := by grind
      rw [this, qabs_of_nonneg (by grind)]
    have h2 : qabs ((1 : Rat) - 0) = 1 := by
      have : (1 : Rat) - 0 = 1 := by grind
      rw [this, qabs_of_nonneg (by grind)]
    rw [h1, h2]; grind

/-! ### Nonlinear Total-Influence Conservation Law -/

/-- Hybrid interpolation vector: equals `1` on coordinates `< k`, and `0` on coordinates `>= k`. -/
def hybridCfg (k i : Nat) : Rat :=
  if i < k then 1 else 0

/-- Headline 43: Nonlinear Total-Influence Conservation Law:
    for ANY (possibly nonlinear) block functional `q : (Nat → Rat) → Rat` that depends on
    `{0, ..., n - 1}` via `q (hybridCfg n) = 1` and `q (hybridCfg 0) = 0` (in particular,
    any constant-preserving block map `q (flat c) = c` depending only on the first `n` sites)
    with coordinate Lipschitz constants `I i`, we MUST have `sum_{i<n} I_i >= 1`. -/
theorem total_influence_conservation (n : Nat) (q : (Nat → Rat) → Rat) (I : Nat → Rat)
    (h0 : q (hybridCfg 0) = 0)
    (h1 : q (hybridCfg n) = 1)
    (hcoord : ∀ i, i < n → ∀ u v, (∀ j, j ≠ i → u j = v j) →
      qabs (q u - q v) ≤ I i * qabs (u i - v i)) :
    1 ≤ rsum n I := by
  have htel := abs_sub_le_rsum_steps 0 n (fun k => q (hybridCfg k))
  simp only [Nat.zero_add] at htel
  rw [h1, h0] at htel
  have hone : qabs ((1 : Rat) - 0) = 1 := by
    have : (1 : Rat) - 0 = 1 := by grind
    rw [this, qabs_of_nonneg (by grind)]
  rw [hone] at htel
  have hstep : rsum n (fun t => qabs (q (hybridCfg (t + 1)) - q (hybridCfg t))) ≤ rsum n I := by
    apply rsum_le_rsum; intro t ht
    have hdiff_only : ∀ j, j ≠ t → hybridCfg (t + 1) j = hybridCfg t j := by
      intro j hj; unfold hybridCfg
      by_cases hlt : j < t
      · have hlt' : j < t + 1 := by omega
        simp [hlt, hlt']
      · have hnot' : ¬ (j < t + 1) := by omega
        simp [hlt, hnot']
    have hlip := hcoord t ht (hybridCfg (t + 1)) (hybridCfg t) hdiff_only
    have hval : qabs (hybridCfg (t + 1) t - hybridCfg t t) = 1 := by
      unfold hybridCfg
      have hlt1 : t < t + 1 := by omega
      have hlt2 : ¬ (t < t) := by omega
      simp only [hlt1, hlt2, ↓reduceIte]
      have : (1 : Rat) - 0 = 1 := by grind
      rw [this, qabs_of_nonneg (by grind)]
    rw [hval] at hlip; grind
  grind

/-- Headline 44: Nonlinear l2 influence floor `n * sum_{i<n} I_i^2 >= 1`
    for ANY constant-preserving (possibly nonlinear) block functional `q`. -/
theorem sum_sq_influence_floor (n : Nat) (q : (Nat → Rat) → Rat) (I : Nat → Rat)
    (h0 : q (hybridCfg 0) = 0)
    (h1 : q (hybridCfg n) = 1)
    (hcoord : ∀ i, i < n → ∀ u v, (∀ j, j ≠ i → u j = v j) →
      qabs (q u - q v) ≤ I i * qabs (u i - v i)) :
    1 ≤ (n : Rat) * rsum n (fun i => I i * I i) := by
  have hsum := total_influence_conservation n q I h0 h1 hcoord
  have hcs := sq_rsum_le_nat_mul_rsum_sq n I
  have hsq : 1 ≤ rsum n I * rsum n I := by
    have h1' : (1 : Rat) * 1 ≤ rsum n I * 1 := qmul_le_mul_right (by grind) hsum
    have h2' : rsum n I * 1 ≤ rsum n I * rsum n I := qmul_le_mul_left (by grind) hsum
    grind
  grind

/-- Headline 45: Uniform block average attains exact equality in both influence floors
    (`sum I_i = 1` and `n * sum I_i^2 = 1` with `I_i = 1 / n`). -/
theorem uniform_average_attains_influence_floors (n : Nat) (hn : 0 < n) :
    let I : Nat → Rat := fun _ => 1 / (n : Rat)
    rsum n I = 1 ∧ (n : Rat) * rsum n (fun i => I i * I i) = 1 := by
  intro I
  have hpos : (0 : Rat) < (n : Rat) := by
    induction n with
    | zero => omega
    | succ k ih =>
      by_cases hk : k = 0
      · subst hk; decide
      · have h1 := ih (Nat.pos_of_ne_zero hk)
        have h2 : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by grind
        grind
  have hne : (n : Rat) ≠ 0 := by grind
  have hinv := Rat.mul_inv_cancel (n : Rat) hne
  have h1 : rsum n I = 1 := by
    dsimp only [I]
    rw [rsum_const, Rat.div_def]
    calc (n : Rat) * (1 * (n : Rat)⁻¹) = (n : Rat) * (n : Rat)⁻¹ := by grind
      _ = 1 := hinv
  have h2 : (n : Rat) * rsum n (fun i => I i * I i) = 1 := by
    dsimp only [I]
    rw [rsum_const, Rat.div_def]
    calc (n : Rat) * ((n : Rat) * ((1 * (n : Rat)⁻¹) * (1 * (n : Rat)⁻¹)))
        = ((n : Rat) * (n : Rat)⁻¹) * ((n : Rat) * (n : Rat)⁻¹) := by grind
      _ = 1 * 1 := by rw [hinv]
      _ = 1 := by grind
  exact ⟨h1, h2⟩

/-- Headline 46: Nonlinear coordinate-max blocking obstruction:
    `q_max u = rmax n u` is flat-preserving (`q_max (flat c) = c`), yet flipping any single
    site `i < n` from `0` to `1` changes `q_max` by `1` (zero coordinate damping: `I_i >= 1`,
    total influence `>= n`). -/
theorem max_block_obstruction (n : Nat) (hn : 0 < n) (i : Nat) (hi : i < n) :
    let e_i : Nat → Rat := fun j => if j = i then 1 else 0
    rmax n (flatCfg 0) = 0 ∧ rmax n (flatCfg 1) = 1 ∧
    qabs (rmax n e_i - rmax n (flatCfg 0)) = 1 := by
  intro e_i
  have h0 : rmax n (flatCfg 0) = 0 := rmax_const hn 0
  have h1 : rmax n (flatCfg 1) = 1 := rmax_const hn 1
  have he_ge : 1 ≤ rmax n e_i := by
    have := le_rmax e_i i hi
    simp only [e_i, ↓reduceIte] at this; exact this
  have he_le : rmax n e_i ≤ 1 := by
    apply rmax_le hn e_i 1
    intro j _; dsimp only [e_i]; split <;> grind
  have he_eq : rmax n e_i = 1 := by grind
  refine ⟨h0, h1, ?_⟩
  rw [he_eq, h0]
  have : (1 : Rat) - 0 = 1 := by grind
  rw [this, qabs_of_nonneg (by grind)]

/-- Headline 47: Nonlinear quadratic observable Lipschitz blow-up:
    `F(y) = y^2` has difference quotient `|F(R) - F(R - d)| = (2R - d) * d` for `0 < d <= R`,
    exceeding any fixed constant `L` once `R > (L + d) / 2`. -/
theorem quadratic_observable_lip_growth (R d L : Rat) (hd0 : 0 < d) (hdR : d ≤ R)
    (hR : L + d < 2 * R) :
    L * d < qabs (R * R - (R - d) * (R - d)) := by
  have hdiff : R * R - (R - d) * (R - d) = (2 * R - d) * d := by grind
  have hnn : 0 ≤ (2 * R - d) * d := qmul_nonneg (by grind) (by grind)
  rw [hdiff, qabs_of_nonneg hnn]
  have hlt : 0 < (2 * R - d - L) * d := by
    have h0 := qmul_nonneg (by grind : 0 ≤ 2 * R - d - L) (by grind : 0 ≤ d)
    have hne : (2 * R - d - L) * d ≠ 0 := by
      intro heq
      have h1 : (2 * R - d - L) * (d * d⁻¹) = 0 := by calc (2 * R - d - L) * (d * d⁻¹) = ((2 * R - d - L) * d) * d⁻¹ := by grind
        _ = 0 * d⁻¹ := by rw [heq]
        _ = 0 := by grind
      rw [Rat.mul_inv_cancel d (by grind)] at h1
      grind
    grind
  grind

/-! ### 4D Volume-Factor Blow-Up Obstructions (Audit of v1 Lemma 7.5) -/

/-- Headline 48: 4D full volume-factor blow-up (v1 Lemma 7.5 audit):
    in `d = 4` with dyadic blocking factor `L = 2`, a depth-`k` block holds `16^k` fine sites.
    Multiplying `16^k` by blocking contraction `(1/4)^k` yields `4^k >= 1 + 3*k` (exponential blow-up!). -/
theorem volume_factor_4d_blowup (k : Nat) :
    qpow 16 k * qpow (1 / 4 : Rat) k = qpow 4 k ∧
    1 + 3 * (k : Rat) ≤ qpow 4 k := by
  have hprod : qpow 16 k * qpow (1 / 4 : Rat) k = qpow 4 k := by
    rw [← qpow_mul_base]
    have h4 : (16 : Rat) * (1 / 4 : Rat) = 4 := by grind
    rw [h4]
  have hgrow : 1 + 3 * (k : Rat) ≤ qpow 4 k := by
    clear hprod
    induction k with
    | zero => unfold qpow; grind
    | succ m ih =>
      rw [qpow_succ]
      have hnat : ((m + 1 : Nat) : Rat) = (m : Rat) + 1 := by grind
      rw [hnat]
      grind
  exact ⟨hprod, hgrow⟩

/-- Headline 49: 4D l2-root link-count exact cancellation (sharp non-summability):
    even with the square-root l2 link-count factor `sqrt(16^k) = 4^k`, multiplying by
    `(1/4)^k` yields `4^k * (1/4)^k = 1` for every `k`, so the N-step sum is `N` (divergent!). -/
theorem volume_factor_l2_root_exact_cancellation (N : Nat) :
    (∀ k : Nat, qpow 4 k * qpow (1 / 4 : Rat) k = 1) ∧
    rsum N (fun k => qpow 4 k * qpow (1 / 4 : Rat) k) = (N : Rat) := by
  have h1 : ∀ k : Nat, qpow 4 k * qpow (1 / 4 : Rat) k = 1 := by
    intro k
    rw [← qpow_mul_base]
    have hmul : (4 : Rat) * (1 / 4 : Rat) = 1 := by grind
    rw [hmul, qpow_one]
  refine ⟨h1, ?_⟩
  rw [rsum_congr (g := fun _ => 1) (fun k _ => h1 k), rsum_const]; grind

/-- Headline 50: Exact phase boundary for volume-compensated blocking contraction:
    for volume factor `V >= 0` and contraction `q >= 0` with `V * q < 1`,
    the cumulative series satisfies `sum_{k<N} V^k * q^k <= 1 / (1 - V * q)` uniformly in `N`. -/
theorem volume_factor_contraction_threshold (V q : Rat) (hV : 0 ≤ V) (hq : 0 ≤ q)
    (hsub : V * q < 1) (N : Nat) :
    rsum N (fun k => qpow V k * qpow q k) ≤ 1 / (1 - V * q) := by
  have hcongr : rsum N (fun k => qpow V k * qpow q k) = rsum N (fun k => qpow (V * q) k) := by
    apply rsum_congr; intro k _; exact (qpow_mul_base V q k).symm
  rw [hcongr]
  have hid := rsum_geom_identity (V * q) N
  have hnn : 0 ≤ qpow (V * q) N := qpow_nonneg (qmul_nonneg hV hq) N
  have hpos : 0 < 1 - V * q := by grind
  have hle : (1 - V * q) * rsum N (fun k => qpow (V * q) k) ≤ 1 := by grind
  have hdiv := qdiv_le_div_of_nonneg_denom hpos hle
  have hcancel : ((1 - V * q) * rsum N (fun k => qpow (V * q) k)) / (1 - V * q) =
      rsum N (fun k => qpow (V * q) k) := by
    rw [Rat.div_def]
    have hinv := Rat.mul_inv_cancel (1 - V * q) (by grind)
    calc ((1 - V * q) * rsum N (fun k => qpow (V * q) k)) * (1 - V * q)⁻¹
        = (1 - V * q) * (1 - V * q)⁻¹ * rsum N (fun k => qpow (V * q) k) := by grind
      _ = 1 * rsum N (fun k => qpow (V * q) k) := by rw [hinv]
      _ = rsum N (fun k => qpow (V * q) k) := by grind
  rw [hcancel] at hdiv
  exact hdiv

end BlockedRGCauchy
