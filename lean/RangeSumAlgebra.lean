/-
  Module 1: RangeSumAlgebra
  Exact finite-sum, rational absolute-value, power, telescoping, Fubini,
  and Cauchy-Schwarz algebra over core Lean 4 Rat (zero external dependencies).
  Namespace: BlockedRGCauchy.
-/

namespace BlockedRGCauchy

/-- Rational absolute value. -/
def qabs (x : Rat) : Rat :=
  if 0 ≤ x then x else -x

/-- Recursive rational power (avoids Rat ^ compatibility pitfalls). -/
def qpow (x : Rat) : Nat → Rat
  | 0 => 1
  | n + 1 => qpow x n * x

/-- Finite indexed sum f 0 + f 1 + ... + f (n - 1). -/
def rsum : Nat → (Nat → Rat) → Rat
  | 0, _ => 0
  | n + 1, f => rsum n f + f n

/-! ### Basic Rat and qabs lemmas -/

theorem qadd_le_add {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  grind

theorem qmul_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b :=
  Rat.mul_nonneg ha hb

theorem qmul_le_mul_left {a b c : Rat} (hc : 0 ≤ c) (hab : a ≤ b) : c * a ≤ c * b :=
  Rat.mul_le_mul_of_nonneg_left hab hc

theorem qmul_le_mul_right {a b c : Rat} (hc : 0 ≤ c) (hab : a ≤ b) : a * c ≤ b * c :=
  Rat.mul_le_mul_of_nonneg_right hab hc

theorem qabs_nonneg (x : Rat) : 0 ≤ qabs x := by
  unfold qabs; split <;> grind

theorem qabs_zero : qabs 0 = 0 := by
  unfold qabs; simp

theorem qabs_neg (x : Rat) : qabs (-x) = qabs x := by
  unfold qabs; split <;> split <;> grind

theorem qabs_of_nonneg {x : Rat} (hx : 0 ≤ x) : qabs x = x := by
  unfold qabs; split <;> grind

theorem qabs_of_nonpos {x : Rat} (hx : x ≤ 0) : qabs x = -x := by
  unfold qabs; split <;> grind

theorem le_qabs (x : Rat) : x ≤ qabs x := by
  unfold qabs; split <;> grind

theorem neg_le_qabs (x : Rat) : -x ≤ qabs x := by
  unfold qabs; split <;> grind

theorem qabs_le_iff {x M : Rat} : qabs x ≤ M ↔ (-M ≤ x ∧ x ≤ M) := by
  unfold qabs; split <;> grind

theorem qabs_add_le (x y : Rat) : qabs (x + y) ≤ qabs x + qabs y := by
  unfold qabs; split <;> split <;> split <;> grind

theorem qabs_sub_comm (x y : Rat) : qabs (x - y) = qabs (y - x) := by
  unfold qabs; split <;> split <;> grind

theorem qabs_sub_le (x y z : Rat) : qabs (x - z) ≤ qabs (x - y) + qabs (y - z) := by
  have h : x - z = (x - y) + (y - z) := by grind
  rw [h]; exact qabs_add_le (x - y) (y - z)

theorem qabs_mul (x y : Rat) : qabs (x * y) = qabs x * qabs y := by
  unfold qabs
  by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y
  · have hxy : 0 ≤ x * y := Rat.mul_nonneg hx hy
    simp [hx, hy, hxy]
  · have hy' : 0 ≤ -y := by grind
    have hxy : 0 ≤ x * (-y) := Rat.mul_nonneg hx hy'
    by_cases h0 : x * y = 0
    · simp [hx, hy, h0]; grind
    · have hnot : ¬ (0 ≤ x * y) := by grind
      simp [hx, hy, hnot]; grind
  · have hx' : 0 ≤ -x := by grind
    have hxy : 0 ≤ (-x) * y := Rat.mul_nonneg hx' hy
    by_cases h0 : x * y = 0
    · simp [hx, hy, h0]; grind
    · have hnot : ¬ (0 ≤ x * y) := by grind
      simp [hx, hy, hnot]; grind
  · have hx' : 0 ≤ -x := by grind
    have hy' : 0 ≤ -y := by grind
    have hxy : 0 ≤ (-x) * (-y) := Rat.mul_nonneg hx' hy'
    have hpos : 0 ≤ x * y := by grind
    simp [hx, hy, hpos]; grind

theorem qsq_nonneg (x : Rat) : 0 ≤ x * x := by
  by_cases hx : 0 ≤ x
  · exact Rat.mul_nonneg hx hx
  · have hx' : 0 ≤ -x := by grind
    have h := Rat.mul_nonneg hx' hx'
    grind

theorem qdiv_pos_of_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  have hinv : 0 < b⁻¹ := by
    by_cases h : 0 < b⁻¹
    · exact h
    · have hneg : 0 ≤ -b⁻¹ := by grind
      have hm := Rat.mul_nonneg (by grind : 0 ≤ b) hneg
      have hbb : b * b⁻¹ = 1 := Rat.mul_inv_cancel b (by grind)
      grind
  have h0 : 0 ≤ a * b⁻¹ := Rat.mul_nonneg (by grind) (by grind)
  have hne : a * b⁻¹ ≠ 0 := by
    intro heq
    have h1 : a * b⁻¹ * b = 0 := by rw [heq]; simp
    have h2 : a * (b⁻¹ * b) = a := by
      rw [Rat.inv_mul_cancel b (by grind)]; grind
    grind
  rw [Rat.div_def]
  grind

theorem qdiv_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  by_cases ha0 : a = 0
  · subst ha0; rw [Rat.div_def]; grind
  · have hpos := qdiv_pos_of_pos (by grind : 0 < a) hb
    grind

theorem qdiv_le_div_of_nonneg_denom {a b c : Rat} (hc : 0 < c) (hab : a ≤ b) :
    a / c ≤ b / c := by
  have hdiff : 0 ≤ (b - a) / c := qdiv_nonneg (by grind) hc
  have heq : (b - a) / c = b / c - a / c := by
    rw [Rat.div_def, Rat.div_def, Rat.div_def]; grind
  grind

theorem qmul_div_cancel {a b : Rat} (hb : b ≠ 0) : (a / b) * b = a := by
  rw [Rat.div_def]
  have h : b⁻¹ * b = 1 := Rat.inv_mul_cancel b hb
  calc (a * b⁻¹) * b = a * (b⁻¹ * b) := by grind
    _ = a * 1 := by rw [h]
    _ = a := by grind

/-! ### qpow lemmas -/

theorem qpow_zero (x : Rat) : qpow x 0 = 1 := rfl

theorem qpow_succ (x : Rat) (n : Nat) : qpow x (n + 1) = qpow x n * x := rfl

theorem qpow_nonneg {x : Rat} (hx : 0 ≤ x) : ∀ n : Nat, 0 ≤ qpow x n
  | 0 => by unfold qpow; grind
  | n + 1 => Rat.mul_nonneg (qpow_nonneg hx n) hx

theorem qpow_pos {x : Rat} (hx : 0 < x) : ∀ n : Nat, 0 < qpow x n
  | 0 => by unfold qpow; grind
  | n + 1 => by
    have ih := qpow_pos hx n
    have h0 : 0 ≤ qpow x n * x := Rat.mul_nonneg (by grind) (by grind)
    have hne : qpow x n * x ≠ 0 := by
      intro heq
      have h1 : (qpow x n * x) * x⁻¹ = 0 := by rw [heq]; simp
      have h2 : x * x⁻¹ = 1 := Rat.mul_inv_cancel x (by grind)
      grind
    simp [qpow]; grind

theorem qpow_add (x : Rat) (m : Nat) : ∀ n : Nat, qpow x (m + n) = qpow x m * qpow x n
  | 0 => by simp [qpow]
  | n + 1 => by
    rw [Nat.add_succ, qpow_succ, qpow_add x m n, qpow_succ]; grind

theorem qpow_mul_base (x y : Rat) : ∀ n : Nat, qpow (x * y) n = qpow x n * qpow y n
  | 0 => by simp [qpow]
  | n + 1 => by
    rw [qpow_succ, qpow_mul_base x y n, qpow_succ, qpow_succ]; grind

theorem qpow_one : ∀ n : Nat, qpow 1 n = 1
  | 0 => rfl
  | n + 1 => by simp [qpow, qpow_one n]

theorem qpow_mono_base {x y : Rat} (hx : 0 ≤ x) (hxy : x ≤ y) :
    ∀ n : Nat, qpow x n ≤ qpow y n
  | 0 => by simp [qpow]
  | n + 1 => by
    have ih := qpow_mono_base hx hxy n
    have h1 : qpow x n * x ≤ qpow y n * x := Rat.mul_le_mul_of_nonneg_right ih hx
    have h2 : qpow y n * x ≤ qpow y n * y :=
      Rat.mul_le_mul_of_nonneg_left hxy (qpow_nonneg (by grind) n)
    simp [qpow]; grind

/-! ### rsum algebra -/

theorem rsum_zero (f : Nat → Rat) : rsum 0 f = 0 := rfl

theorem rsum_succ (n : Nat) (f : Nat → Rat) : rsum (n + 1) f = rsum n f + f n := rfl

theorem rsum_congr {n : Nat} {f g : Nat → Rat} (h : ∀ i, i < n → f i = g i) :
    rsum n f = rsum n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [rsum]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem rsum_add (n : Nat) (f g : Nat → Rat) :
    rsum n (fun i => f i + g i) = rsum n f + rsum n g := by
  induction n with
  | zero => simp [rsum]; grind
  | succ k ih => simp [rsum, ih]; grind

theorem rsum_sub (n : Nat) (f g : Nat → Rat) :
    rsum n (fun i => f i - g i) = rsum n f - rsum n g := by
  induction n with
  | zero => simp [rsum]; grind
  | succ k ih => simp [rsum, ih]; grind

theorem rsum_neg (n : Nat) (f : Nat → Rat) :
    rsum n (fun i => -f i) = -rsum n f := by
  induction n with
  | zero => simp [rsum]
  | succ k ih => simp [rsum, ih]; grind

theorem rsum_scale_left (n : Nat) (c : Rat) (f : Nat → Rat) :
    rsum n (fun i => c * f i) = c * rsum n f := by
  induction n with
  | zero => simp [rsum]
  | succ k ih => simp [rsum, ih]; grind

theorem rsum_scale_right (n : Nat) (c : Rat) (f : Nat → Rat) :
    rsum n (fun i => f i * c) = rsum n f * c := by
  induction n with
  | zero => simp [rsum]
  | succ k ih => simp [rsum, ih]; grind

theorem rsum_const (n : Nat) (c : Rat) : rsum n (fun _ => c) = (n : Rat) * c := by
  induction n with
  | zero => simp [rsum]
  | succ k ih => simp [rsum, ih]; grind

theorem rsum_zero_fn (n : Nat) : rsum n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [rsum, ih]; grind

theorem rsum_le_rsum {n : Nat} {f g : Nat → Rat} (h : ∀ i, i < n → f i ≤ g i) :
    rsum n f ≤ rsum n g := by
  induction n with
  | zero => simp [rsum]
  | succ k ih =>
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h k (Nat.lt_succ_self k)
    simp only [rsum]; grind

theorem rsum_nonneg {n : Nat} {f : Nat → Rat} (h : ∀ i, i < n → 0 ≤ f i) :
    0 ≤ rsum n f := by
  have := rsum_le_rsum (n := n) (f := fun _ => 0) (g := f) h
  rw [rsum_zero_fn] at this
  exact this

/-- Headline 1: Finite triangle inequality for indexed sums. -/
theorem rsum_abs_le (n : Nat) (f : Nat → Rat) :
    qabs (rsum n f) ≤ rsum n (fun i => qabs (f i)) := by
  induction n with
  | zero => simp [rsum, qabs_zero]
  | succ k ih =>
    simp only [rsum]
    have h := qabs_add_le (rsum k f) (f k)
    grind

/-- Headline 2: Index-splitting identity for finite sums. -/
theorem rsum_split (m r : Nat) (f : Nat → Rat) :
    rsum (m + r) f = rsum m f + rsum r (fun t => f (m + t)) := by
  induction r with
  | zero => simp [rsum]; grind
  | succ k ih =>
    rw [Nat.add_succ, rsum_succ, ih, rsum_succ]; grind

/-- Headline 3: Finite telescoping sum identity. -/
theorem rsum_telescope (m r : Nat) (a : Nat → Rat) :
    rsum r (fun t => a (m + t + 1) - a (m + t)) = a (m + r) - a m := by
  induction r with
  | zero => simp [rsum]; grind
  | succ k ih =>
    rw [rsum_succ, ih, Nat.add_succ]; grind

/-- Headline 4: Finite telescoping modulus inequality. -/
theorem abs_sub_le_rsum_steps (m r : Nat) (a : Nat → Rat) :
    qabs (a (m + r) - a m) ≤ rsum r (fun t => qabs (a (m + t + 1) - a (m + t))) := by
  rw [← rsum_telescope m r a]
  exact rsum_abs_le r (fun t => a (m + t + 1) - a (m + t))

/-- Headline 5: Finite Fubini theorem (exchange of double sums). -/
theorem rsum_swap (n m : Nat) (f : Nat → Nat → Rat) :
    rsum n (fun i => rsum m (fun j => f i j)) =
      rsum m (fun j => rsum n (fun i => f i j)) := by
  induction n with
  | zero => simp [rsum, rsum_zero_fn]
  | succ k ih =>
    simp only [rsum]
    rw [ih, ← rsum_add]

/-- Headline 6: Kronecker delta evaluation inside a finite sum. -/
theorem rsum_ite_eq (m : Nat) (y : Nat) (hy : y < m) (v : Rat) :
    rsum m (fun j => if y = j then v else 0) = v := by
  induction m with
  | zero => omega
  | succ k ih =>
    simp only [rsum]
    by_cases h : y = k
    · subst h
      have hzero : rsum y (fun j => if y = j then v else 0) = 0 := by
        rw [rsum_congr (g := fun _ => 0)]
        · exact rsum_zero_fn y
        · intro i hi; have hne : y ≠ i := by omega
          simp [hne]
      simp [hzero]; grind
    · have hlt : y < k := by omega
      simp [h, ih hlt]; grind

/-- Headline 7: Partition of a finite sum by a decidable predicate P. -/
theorem rsum_partition (n : Nat) (P : Nat → Prop) [DecidablePred P] (f : Nat → Rat) :
    rsum n f =
      rsum n (fun i => if P i then f i else 0) +
      rsum n (fun i => if P i then 0 else f i) := by
  induction n with
  | zero => simp [rsum]; grind
  | succ k ih =>
    simp only [rsum]
    by_cases hp : P k <;> simp [hp, ih] <;> grind

/-- Headline 8: Exact algebraic geometric-sum identity (1 - q) * sum_{t<r} q^t = 1 - q^r. -/
theorem rsum_geom_identity (q : Rat) (r : Nat) :
    (1 - q) * rsum r (fun t => qpow q t) = 1 - qpow q r := by
  induction r with
  | zero => simp [rsum, qpow]; grind
  | succ k ih =>
    rw [rsum_succ, qpow_succ]
    have hdist : (1 - q) * (rsum k (fun t => qpow q t) + qpow q k) =
        (1 - q) * rsum k (fun t => qpow q t) + (1 - q) * qpow q k := by grind
    rw [hdist, ih]
    grind

/-- Headline 9: Exact finite Lagrange identity for squared sums. -/
theorem lagrange_sum_sq (n : Nat) (a b : Nat → Rat) :
    (rsum n (fun i => a i * a i)) * (rsum n (fun i => b i * b i)) -
      (rsum n (fun i => a i * b i)) * (rsum n (fun i => a i * b i)) =
    rsum n (fun i => rsum n (fun j => (a i * b j - a j * b i) * (a i * b j - a j * b i))) / 2 := by
  have h2 :
      2 * ((rsum n (fun i => a i * a i)) * (rsum n (fun i => b i * b i)) -
        (rsum n (fun i => a i * b i)) * (rsum n (fun i => a i * b i))) =
      rsum n (fun i => rsum n (fun j => (a i * b j - a j * b i) * (a i * b j - a j * b i))) := by
    have hexpand :
        rsum n (fun i => rsum n (fun j => (a i * b j - a j * b i) * (a i * b j - a j * b i))) =
        rsum n (fun i => rsum n (fun j => (a i * a i) * (b j * b j))) +
        rsum n (fun i => rsum n (fun j => (a j * a j) * (b i * b i))) -
        2 * rsum n (fun i => rsum n (fun j => (a i * b i) * (a j * b j))) := by
      have hterm : ∀ i j,
          (a i * b j - a j * b i) * (a i * b j - a j * b i) =
          (a i * a i) * (b j * b j) + (a j * a j) * (b i * b i) - 2 * ((a i * b i) * (a j * b j)) := by
        intro i j; grind
      calc rsum n (fun i => rsum n (fun j => (a i * b j - a j * b i) * (a i * b j - a j * b i)))
          = rsum n (fun i => rsum n (fun j =>
              ((a i * a i) * (b j * b j) + (a j * a j) * (b i * b i)) -
              2 * ((a i * b i) * (a j * b j)))) := by
            apply rsum_congr; intro i _; apply rsum_congr; intro j _; exact hterm i j
        _ = rsum n (fun i =>
              (rsum n (fun j => (a i * a i) * (b j * b j)) +
               rsum n (fun j => (a j * a j) * (b i * b i))) -
              2 * rsum n (fun j => (a i * b i) * (a j * b j))) := by
            apply rsum_congr; intro i _
            rw [rsum_sub, rsum_add, rsum_scale_left n 2 (fun j => a i * b i * (a j * b j))]
        _ = (rsum n (fun i => rsum n (fun j => (a i * a i) * (b j * b j))) +
             rsum n (fun i => rsum n (fun j => (a j * a j) * (b i * b i)))) -
            2 * rsum n (fun i => rsum n (fun j => (a i * b i) * (a j * b j))) := by
            rw [rsum_sub, rsum_add, rsum_scale_left n 2]
    rw [hexpand]
    have hA : rsum n (fun i => rsum n (fun j => (a i * a i) * (b j * b j))) =
        rsum n (fun i => a i * a i) * rsum n (fun j => b j * b j) := by
      calc rsum n (fun i => rsum n (fun j => (a i * a i) * (b j * b j)))
          = rsum n (fun i => (a i * a i) * rsum n (fun j => b j * b j)) := by
            apply rsum_congr; intro i _; exact rsum_scale_left n (a i * a i) (fun j => b j * b j)
        _ = rsum n (fun i => a i * a i) * rsum n (fun j => b j * b j) :=
            rsum_scale_right n _ (fun i => a i * a i)
    have hB : rsum n (fun i => rsum n (fun j => (a j * a j) * (b i * b i))) =
        rsum n (fun i => a i * a i) * rsum n (fun j => b j * b j) := by
      rw [rsum_swap]
      exact hA
    have hC : rsum n (fun i => rsum n (fun j => (a i * b i) * (a j * b j))) =
        rsum n (fun i => a i * b i) * rsum n (fun j => a j * b j) := by
      calc rsum n (fun i => rsum n (fun j => (a i * b i) * (a j * b j)))
          = rsum n (fun i => (a i * b i) * rsum n (fun j => a j * b j)) := by
            apply rsum_congr; intro i _; exact rsum_scale_left n (a i * b i) (fun j => a j * b j)
        _ = rsum n (fun i => a i * b i) * rsum n (fun j => a j * b j) :=
            rsum_scale_right n _ (fun i => a i * b i)
    rw [hA, hB, hC]; grind
  grind

/-- Headline 10: Finite Cauchy-Schwarz inequality over Rat. -/
theorem cauchy_schwarz_rsum (n : Nat) (a b : Nat → Rat) :
    (rsum n (fun i => a i * b i)) * (rsum n (fun i => a i * b i)) ≤
      (rsum n (fun i => a i * a i)) * (rsum n (fun i => b i * b i)) := by
  have hL := lagrange_sum_sq n a b
  have hnn : 0 ≤ rsum n (fun i => rsum n (fun j =>
      (a i * b j - a j * b i) * (a i * b j - a j * b i))) := by
    apply rsum_nonneg; intro i _
    apply rsum_nonneg; intro j _
    exact qsq_nonneg _
  have hdiv : 0 ≤ rsum n (fun i => rsum n (fun j =>
      (a i * b j - a j * b i) * (a i * b j - a j * b i))) / 2 :=
    qdiv_nonneg hnn (by decide : (0 : Rat) < 2)
  grind

/-- Headline 11: Quadratic-mean inequality (sum a_i)^2 <= n * sum a_i^2. -/
theorem sq_rsum_le_nat_mul_rsum_sq (n : Nat) (a : Nat → Rat) :
    (rsum n a) * (rsum n a) ≤ (n : Rat) * rsum n (fun i => a i * a i) := by
  have h := cauchy_schwarz_rsum n a (fun _ => 1)
  have h1 : rsum n (fun i => a i * 1) = rsum n a := by
    apply rsum_congr; intro i _; grind
  have h2 : rsum n (fun _ => (1 : Rat) * 1) = (n : Rat) := by
    have := rsum_const n 1
    calc rsum n (fun _ => (1 : Rat) * 1) = rsum n (fun _ => (1 : Rat)) := by
          apply rsum_congr; intro i _; grind
      _ = (n : Rat) * 1 := this
      _ = (n : Rat) := by grind
  rw [h1, h2] at h
  grind

end BlockedRGCauchy
