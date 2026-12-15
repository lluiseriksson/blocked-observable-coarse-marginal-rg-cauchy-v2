/-
  Module 3: TransportAndTruncation
  Exact conditioning/truncation calculus (sharpening v1 Lemma 7.3 by factor 2
  with exact l1 identity and saturation witness), coupling transport and pushed
  Lipschitz transport bounds, discrete Duhamel / Boltzmann tilt covariance
  identities, and the unified two-channel finite-lattice RG step decomposition.
  Namespace: BlockedRGCauchy.
-/
import CoarseMarginalTower

namespace BlockedRGCauchy

/-- Event mass `w(S) = sum_{x < n, S x} w x`. -/
def eventMass (n : Nat) (w : Nat → Rat) (S : Nat → Prop) [DecidablePred S] : Rat :=
  rsum n (fun x => if S x then w x else 0)

/-- Complement mass `w(S^c) = sum_{x < n, ¬S x} w x`. -/
def compMass (n : Nat) (w : Nat → Rat) (S : Nat → Prop) [DecidablePred S] : Rat :=
  rsum n (fun x => if S x then 0 else w x)

/-- Conditioned weight vector `w(. | S)` supported on `S`. -/
def condWeight (n : Nat) (w : Nat → Rat) (S : Nat → Prop) [DecidablePred S] (x : Nat) : Rat :=
  if S x then w x / eventMass n w S else 0

theorem eventMass_add_compMass (n : Nat) (w : Nat → Rat) (S : Nat → Prop) [DecidablePred S] :
    eventMass n w S + compMass n w S = rsum n w := by
  unfold eventMass compMass
  exact (rsum_partition n S w).symm

/-- Headline 26: Conditioned weight vector has unit total mass whenever `w(S) > 0`. -/
theorem condWeight_mass (n : Nat) (w : Nat → Rat) (S : Nat → Prop) [DecidablePred S]
    (hs : 0 < eventMass n w S) :
    rsum n (condWeight n w S) = 1 := by
  unfold condWeight
  have hpull : rsum n (fun x => if S x then w x / eventMass n w S else 0) =
      rsum n (fun x => (if S x then w x else 0) * (eventMass n w S)⁻¹) := by
    apply rsum_congr; intro x _
    by_cases hx : S x
    · simp only [hx, ↓reduceIte, Rat.div_def]
    · simp only [hx, ↓reduceIte]; grind
  rw [hpull, rsum_scale_right]
  change eventMass n w S * (eventMass n w S)⁻¹ = 1
  exact Rat.mul_inv_cancel (eventMass n w S) (by grind)

/-- Headline 27: Conditioned weight vector preserves nonnegativity. -/
theorem condWeight_nonneg (n : Nat) (w : Nat → Rat) (S : Nat → Prop) [DecidablePred S]
    (hw : ∀ x, x < n → 0 ≤ w x) (hs : 0 < eventMass n w S) (x : Nat) (hx : x < n) :
    0 ≤ condWeight n w S x := by
  unfold condWeight
  split
  · exact qdiv_nonneg (hw x hx) hs
  · grind

/-- Headline 28: Exact conditioning/truncation error identity:
    `E_w[f] - E_{w|S}[f] = sum_{x notin S} w(x) * (f(x) - E_{w|S}[f])`. -/
theorem truncation_error_identity (n : Nat) (w f : Nat → Rat)
    (S : Nat → Prop) [DecidablePred S]
    (hmass : rsum n w = 1) (hs : 0 < eventMass n w S) :
    expect n w f - expect n (condWeight n w S) f =
      rsum n (fun x => if S x then 0 else w x * (f x - expect n (condWeight n w S) f)) := by
  let muS := expect n (condWeight n w S) f
  have hpart := rsum_partition n S (fun x => w x * f x)
  have hS_part : rsum n (fun x => if S x then w x * f x else 0) = eventMass n w S * muS := by
    dsimp only [muS]
    unfold expect condWeight
    have heq : rsum n (fun x => (if S x then w x / eventMass n w S else 0) * f x) =
        rsum n (fun x => (if S x then w x * f x else 0) * (eventMass n w S)⁻¹) := by
      apply rsum_congr; intro x _
      by_cases hx : S x
      · simp only [hx, ↓reduceIte, Rat.div_def]; grind
      · simp only [hx, ↓reduceIte]; grind
    rw [heq, rsum_scale_right]
    have hinv : eventMass n w S * (eventMass n w S)⁻¹ = 1 :=
      Rat.mul_inv_cancel (eventMass n w S) (by grind)
    calc rsum n (fun x => if S x then w x * f x else 0)
        = (rsum n (fun x => if S x then w x * f x else 0)) * (eventMass n w S * (eventMass n w S)⁻¹) := by
          rw [hinv]; grind
      _ = eventMass n w S * ((rsum n (fun x => if S x then w x * f x else 0)) * (eventMass n w S)⁻¹) := by
          grind
  have hcomp_mass : compMass n w S = 1 - eventMass n w S := by
    have h := eventMass_add_compMass n w S
    rw [hmass] at h; grind
  have hrhs : rsum n (fun x => if S x then 0 else w x * (f x - muS)) =
      rsum n (fun x => if S x then 0 else w x * f x) - compMass n w S * muS := by
    unfold compMass
    rw [← rsum_scale_right, ← rsum_sub]
    apply rsum_congr; intro x _
    by_cases hx : S x
    · simp only [hx, ↓reduceIte]; grind
    · simp only [hx, ↓reduceIte]; grind
  rw [hrhs, hcomp_mass]
  change rsum n (fun x => w x * f x) - muS = _
  rw [hpart, hS_part]
  grind

/-- Headline 29: Sharp oscillation truncation bound (factor-2 improvement over v1 Lemma 7.3):
    for `lo <= f <= hi`, `|E_w[f] - E_{w|S}[f]| <= (hi - lo) * (1 - w(S))`. -/
theorem truncation_error_le_osc (n : Nat) (w f : Nat → Rat)
    (S : Nat → Prop) [DecidablePred S] (lo hi : Rat)
    (hw : ∀ x, x < n → 0 ≤ w x) (hmass : rsum n w = 1) (hs : 0 < eventMass n w S)
    (hf : ∀ x, x < n → lo ≤ f x ∧ f x ≤ hi) :
    qabs (expect n w f - expect n (condWeight n w S) f) ≤
      (hi - lo) * (1 - eventMass n w S) := by
  let muS := expect n (condWeight n w S) f
  have hmu_lo : lo ≤ muS := by
    dsimp only [muS]; unfold expect
    have h1 : rsum n (fun x => condWeight n w S x * lo) ≤
        rsum n (fun x => condWeight n w S x * f x) := by
      apply rsum_le_rsum; intro x hx
      exact qmul_le_mul_left (condWeight_nonneg n w S hw hs x hx) (hf x hx).1
    rw [rsum_scale_right, condWeight_mass n w S hs] at h1
    grind
  have hmu_hi : muS ≤ hi := by
    dsimp only [muS]; unfold expect
    have h1 : rsum n (fun x => condWeight n w S x * f x) ≤
        rsum n (fun x => condWeight n w S x * hi) := by
      apply rsum_le_rsum; intro x hx
      exact qmul_le_mul_left (condWeight_nonneg n w S hw hs x hx) (hf x hx).2
    rw [rsum_scale_right, condWeight_mass n w S hs] at h1
    grind
  rw [truncation_error_identity n w f S hmass hs]
  have hcomp_mass : compMass n w S = 1 - eventMass n w S := by
    have h := eventMass_add_compMass n w S
    rw [hmass] at h; grind
  calc qabs (rsum n (fun x => if S x then 0 else w x * (f x - muS)))
      ≤ rsum n (fun x => qabs (if S x then 0 else w x * (f x - muS))) := rsum_abs_le n _
    _ ≤ rsum n (fun x => if S x then 0 else w x * (hi - lo)) := by
        apply rsum_le_rsum; intro x hx
        by_cases hSx : S x
        · simp only [hSx, ↓reduceIte, qabs_zero]; grind
        · simp only [hSx, ↓reduceIte]
          rw [qabs_mul, qabs_of_nonneg (hw x hx)]
          have hdiff : qabs (f x - muS) ≤ hi - lo := by
            have ⟨hlo, hhi⟩ := hf x hx
            rw [qabs_le_iff]; constructor <;> grind
          exact qmul_le_mul_left (hw x hx) hdiff
    _ = compMass n w S * (hi - lo) := by
        unfold compMass
        rw [← rsum_scale_right]
        apply rsum_congr; intro x _
        split <;> grind
    _ = (hi - lo) * (1 - eventMass n w S) := by rw [hcomp_mass]; grind

/-- Headline 30: Exact l1 distance between unconditional and conditioned distributions:
    `||w - w(.|S)||_1 = 2 * (1 - w(S))`. -/
theorem l1_uncond_cond_eq (n : Nat) (w : Nat → Rat)
    (S : Nat → Prop) [DecidablePred S]
    (hw : ∀ x, x < n → 0 ≤ w x) (hmass : rsum n w = 1) (hs : 0 < eventMass n w S) :
    l1dist n w (condWeight n w S) = 2 * (1 - eventMass n w S) := by
  have hs_le_one : eventMass n w S ≤ 1 := by
    have h := eventMass_add_compMass n w S
    have hcnn : 0 ≤ compMass n w S := by
      unfold compMass; apply rsum_nonneg; intro x hx
      split
      · grind
      · exact hw x hx
    rw [hmass] at h; grind
  have hcomp_mass : compMass n w S = 1 - eventMass n w S := by
    have h := eventMass_add_compMass n w S
    rw [hmass] at h; grind
  unfold l1dist
  rw [rsum_partition n S (fun x => qabs (w x - condWeight n w S x))]
  have hpart1 : rsum n (fun x => if S x then qabs (w x - condWeight n w S x) else 0) =
      1 - eventMass n w S := by
    have heq : rsum n (fun x => if S x then qabs (w x - condWeight n w S x) else 0) =
        rsum n (fun x => if S x then condWeight n w S x - w x else 0) := by
      apply rsum_congr; intro x hx
      by_cases hSx : S x
      · simp only [hSx, ↓reduceIte]
        have hle : w x ≤ condWeight n w S x := by
          unfold condWeight; simp only [hSx, ↓reduceIte]
          have h1 : w x * eventMass n w S ≤ w x * 1 := qmul_le_mul_left (hw x hx) hs_le_one
          have h2 : (w x * eventMass n w S) / eventMass n w S ≤ w x / eventMass n w S :=
            qdiv_le_div_of_nonneg_denom hs (by grind)
          have h3 : (w x * eventMass n w S) / eventMass n w S = w x := by
            rw [Rat.div_def]
            have hinv := Rat.mul_inv_cancel (eventMass n w S) (by grind)
            calc (w x * eventMass n w S) * (eventMass n w S)⁻¹
                = w x * (eventMass n w S * (eventMass n w S)⁻¹) := by grind
              _ = w x * 1 := by rw [hinv]
              _ = w x := by grind
          grind
        have hnp : w x - condWeight n w S x ≤ 0 := by grind
        rw [qabs_of_nonpos hnp]; grind
      · simp only [hSx, ↓reduceIte]
    rw [heq]
    have hsplit : rsum n (fun x => if S x then condWeight n w S x - w x else 0) =
        rsum n (condWeight n w S) - eventMass n w S := by
      unfold eventMass
      rw [← rsum_sub]
      apply rsum_congr; intro x _
      by_cases hSx : S x
      · simp only [hSx, ↓reduceIte]
      · unfold condWeight; simp only [hSx, ↓reduceIte]; grind
    rw [hsplit, condWeight_mass n w S hs]
  have hpart2 : rsum n (fun x => if S x then 0 else qabs (w x - condWeight n w S x)) =
      1 - eventMass n w S := by
    have heq : rsum n (fun x => if S x then 0 else qabs (w x - condWeight n w S x)) =
        compMass n w S := by
      unfold compMass
      apply rsum_congr; intro x hx
      by_cases hSx : S x
      · simp only [hSx, ↓reduceIte]
      · unfold condWeight; simp only [hSx, ↓reduceIte]
        have hsub : w x - 0 = w x := by grind
        rw [hsub, qabs_of_nonneg (hw x hx)]
    rw [heq, hcomp_mass]
  rw [hpart1, hpart2]; grind

/-- Headline 31: Exact 2-point saturation witness for `truncation_error_le_osc`:
    for every `0 < s <= 1` and `lo <= hi`, equality `|E_w f - E_{w|S} f| = (hi - lo)(1 - s)` holds. -/
theorem truncation_sharp_witness (s lo hi : Rat) (hs0 : 0 < s) (hs1 : s ≤ 1) (hlh : lo ≤ hi) :
    let w : Nat → Rat := fun x => if x = 0 then s else 1 - s
    let f : Nat → Rat := fun x => if x = 0 then lo else hi
    let S : Nat → Prop := fun x => x = 0
    rsum 2 w = 1 ∧ eventMass 2 w S = s ∧
    qabs (expect 2 w f - expect 2 (condWeight 2 w S) f) = (hi - lo) * (1 - s) := by
  intro w f S
  have hw : rsum 2 w = 1 := by simp [rsum, w]; grind
  have hmassS : eventMass 2 w S = s := by simp [eventMass, rsum, w, S]; grind
  have hcond0 : condWeight 2 w S 0 = 1 := by
    unfold condWeight; rw [hmassS]
    simp only [S, w, ↓reduceIte]
    rw [Rat.div_def]; exact Rat.mul_inv_cancel s (by grind)
  have hcond1 : condWeight 2 w S 1 = 0 := by
    unfold condWeight; simp [S]
  have hexpS : expect 2 (condWeight 2 w S) f = lo := by
    unfold expect; simp only [rsum]
    rw [hcond0, hcond1]
    simp only [f, ↓reduceIte]; grind
  have hexpW : expect 2 w f = s * lo + (1 - s) * hi := by
    unfold expect; simp only [rsum, w, f]; simp; grind
  have hdiff : expect 2 w f - expect 2 (condWeight 2 w S) f = (hi - lo) * (1 - s) := by
    rw [hexpW, hexpS]; grind
  have hnn : 0 ≤ (hi - lo) * (1 - s) := qmul_nonneg (by grind) (by grind)
  refine ⟨hw, hmassS, ?_⟩
  rw [hdiff, qabs_of_nonneg hnn]

/-! ### Coupling Transport & Pushed Blocking Transport -/

/-- Transport cost of a coupling `pi` under ground distance `d`. -/
def couplingCost (n m : Nat) (pi d : Nat → Nat → Rat) : Rat :=
  rsum n (fun x => rsum m (fun y => pi x y * d x y))

/-- Headline 32: Finite coupling transport inequality (Kantorovich-Rubinstein upper bound). -/
theorem coupling_transport_bound (n m : Nat) (u v f g : Nat → Rat)
    (pi d : Nat → Nat → Rat) (L : Rat)
    (hpi_nn : ∀ x y, x < n → y < m → 0 ≤ pi x y)
    (hmarg1 : ∀ x, x < n → rsum m (fun y => pi x y) = u x)
    (hmarg2 : ∀ y, y < m → rsum n (fun x => pi x y) = v y)
    (hLip : ∀ x y, x < n → y < m → qabs (f x - g y) ≤ L * d x y) :
    qabs (expect n u f - expect m v g) ≤ L * couplingCost n m pi d := by
  have h1 : expect n u f = rsum n (fun x => rsum m (fun y => pi x y * f x)) := by
    unfold expect
    apply rsum_congr; intro x hx
    rw [← hmarg1 x hx, rsum_scale_right]
  have h2 : expect m v g = rsum n (fun x => rsum m (fun y => pi x y * g y)) := by
    unfold expect
    rw [rsum_swap]
    apply rsum_congr; intro y hy
    rw [← hmarg2 y hy, rsum_scale_right]
  have hdiff : expect n u f - expect m v g =
      rsum n (fun x => rsum m (fun y => pi x y * (f x - g y))) := by
    rw [h1, h2, ← rsum_sub]
    apply rsum_congr; intro x _
    rw [← rsum_sub]
    apply rsum_congr; intro y _; grind
  rw [hdiff]
  calc qabs (rsum n (fun x => rsum m (fun y => pi x y * (f x - g y))))
      ≤ rsum n (fun x => qabs (rsum m (fun y => pi x y * (f x - g y)))) := rsum_abs_le n _
    _ ≤ rsum n (fun x => rsum m (fun y => qabs (pi x y * (f x - g y)))) := by
        apply rsum_le_rsum; intro x _; exact rsum_abs_le m _
    _ ≤ rsum n (fun x => rsum m (fun y => pi x y * (L * d x y))) := by
        apply rsum_le_rsum; intro x hx
        apply rsum_le_rsum; intro y hy
        rw [qabs_mul, qabs_of_nonneg (hpi_nn x y hx hy)]
        exact qmul_le_mul_left (hpi_nn x y hx hy) (hLip x y hx hy)
    _ = L * couplingCost n m pi d := by
        unfold couplingCost
        rw [← rsum_scale_left]
        apply rsum_congr; intro x _
        rw [← rsum_scale_left]
        apply rsum_congr; intro y _; grind

/-- Headline 33: Pushed-blocking coupling transport bound (honest Lipschitz composition):
    if `d'(Qx, Qy) <= K * d(x, y)` and `|F(a) - F(b)| <= L * d'(a, b)`, then
    `|E_{Q_* u} F - E_{Q_* v} F| <= L * K * couplingCost`. -/
theorem pushed_coupling_transport_bound (n m : Nat) (Q : Nat → Nat)
    (u v F : Nat → Rat) (pi d d' : Nat → Nat → Rat) (L K : Rat)
    (hQ : ∀ x, x < n → Q x < m)
    (hL : 0 ≤ L)
    (hpi_nn : ∀ x y, x < n → y < n → 0 ≤ pi x y)
    (hmarg1 : ∀ x, x < n → rsum n (fun y => pi x y) = u x)
    (hmarg2 : ∀ y, y < n → rsum n (fun x => pi x y) = v y)
    (hF_Lip : ∀ a b, a < m → b < m → qabs (F a - F b) ≤ L * d' a b)
    (hQ_Lip : ∀ x y, x < n → y < n → d' (Q x) (Q y) ≤ K * d x y) :
    qabs (expect m (push n Q u) F - expect m (push n Q v) F) ≤
      (L * K) * couplingCost n n pi d := by
  rw [expect_push n m Q u F hQ, expect_push n m Q v F hQ]
  apply coupling_transport_bound n n u v (fun x => F (Q x)) (fun y => F (Q y)) pi d (L * K)
    hpi_nn hmarg1 hmarg2
  intro x y hx hy
  have h1 := hF_Lip (Q x) (Q y) (hQ x hx) (hQ y hy)
  have h2 := qmul_le_mul_left hL (hQ_Lip x y hx hy)
  grind

/-! ### Discrete Duhamel Perturbation & Boltzmann Tilt Covariance Identity -/

/-- Finite covariance `Cov_w(f, g) = E_w[f * g] - E_w[f] * E_w[g]`. -/
def qcov (n : Nat) (w f g : Nat → Rat) : Rat :=
  expect n w (fun x => f x * g x) - expect n w f * expect n w g

/-- Headline 34: Exact Boltzmann/Radon-Nikodym tilt identity (discrete Duhamel generator):
    if `w1 x = (w0 x * phi x) / Z` with `Z = E_{w0}[phi] > 0` and `sum w0 = 1`, then
    `E_{w1}[f] - E_{w0}[f] = Cov_{w0}(f, phi) / E_{w0}[phi]`. -/
theorem boltzmann_tilt_cov_identity (n : Nat) (w0 phi f : Nat → Rat)
    (hZ : 0 < expect n w0 phi) :
    let Z := expect n w0 phi
    let w1 : Nat → Rat := fun x => (w0 x * phi x) / Z
    expect n w1 f - expect n w0 f = qcov n w0 f phi / Z := by
  intro Z w1
  have hZne : Z ≠ 0 := by grind
  have hw1f : expect n w1 f = expect n w0 (fun x => f x * phi x) / Z := by
    unfold expect
    dsimp only [w1]
    rw [Rat.div_def, ← rsum_scale_right]
    apply rsum_congr; intro x _
    rw [Rat.div_def]; grind
  rw [hw1f]
  unfold qcov
  have heq : (expect n w0 (fun x => f x * phi x) - expect n w0 f * Z) / Z =
      expect n w0 (fun x => f x * phi x) / Z - expect n w0 f := by
    rw [Rat.div_def, Rat.div_def]
    have hinv := Rat.mul_inv_cancel Z hZne
    calc (expect n w0 (fun x => f x * phi x) - expect n w0 f * Z) * Z⁻¹
        = expect n w0 (fun x => f x * phi x) * Z⁻¹ - expect n w0 f * (Z * Z⁻¹) := by grind
      _ = expect n w0 (fun x => f x * phi x) * Z⁻¹ - expect n w0 f * 1 := by rw [hinv]
      _ = expect n w0 (fun x => f x * phi x) * Z⁻¹ - expect n w0 f := by grind
  rw [heq]

/-- Headline 35: Discrete Duhamel multi-step interpolation telescope:
    for any `M`-step discrete interpolation path `path 0, ..., path M` of weight vectors
    with per-step covariance/error envelope `stepErr t`,
    `|E_{path M} f - E_{path 0} f| <= sum_{t<M} stepErr t`. -/
theorem discrete_duhamel_telescope (n M : Nat) (path : Nat → Nat → Rat)
    (f stepErr : Nat → Rat)
    (hstep : ∀ t, t < M → qabs (expect n (path (t + 1)) f - expect n (path t) f) ≤ stepErr t) :
    qabs (expect n (path M) f - expect n (path 0) f) ≤ rsum M stepErr := by
  have htel := abs_sub_le_rsum_steps 0 M (fun t => expect n (path t) f)
  simp only [Nat.zero_add] at htel
  have hle : rsum M (fun t => qabs (expect n (path (t + 1)) f - expect n (path t) f)) ≤
      rsum M stepErr := rsum_le_rsum hstep
  grind

/-- Headline 36: Exact convex-interpolation step identity:
    along `w_t = (1 - t/M) w_0 + (t/M) w_1`, each step satisfies
    `E_{w_{t+1}}[f] - E_{w_t}[f] = (1/M) * (E_{w_1}[f] - E_{w_0}[f])`. -/
theorem nat_cast_pos_rat {M : Nat} (hM : 0 < M) : (0 : Rat) < (M : Rat) := by
  induction M with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; decide
    · have h1 := ih (Nat.pos_of_ne_zero hk)
      have h2 : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by grind
      grind

theorem convex_interp_step_identity (n M t : Nat) (hM : 0 < M) (w0 w1 f : Nat → Rat) :
    let wt (k : Nat) (x : Nat) : Rat := (1 - (k : Rat) / (M : Rat)) * w0 x + ((k : Rat) / (M : Rat)) * w1 x
    (∀ x, wt 0 x = w0 x) ∧
    (∀ x, wt M x = w1 x) ∧
    expect n (wt (t + 1)) f - expect n (wt t) f =
      (1 / (M : Rat)) * (expect n w1 f - expect n w0 f) := by
  intro wt
  have hMpos : (0 : Rat) < (M : Rat) := nat_cast_pos_rat hM
  have hMne : (M : Rat) ≠ 0 := by grind
  have h0 : ∀ x, wt 0 x = w0 x := by
    intro x; dsimp only [wt]; rw [Rat.div_def]; grind
  have h1end : ∀ x, wt M x = w1 x := by
    intro x; dsimp only [wt]; rw [Rat.div_def, Rat.mul_inv_cancel (M : Rat) hMne]; grind
  refine ⟨h0, h1end, ?_⟩
  unfold expect
  rw [← rsum_sub, ← rsum_sub, ← rsum_scale_left]
  apply rsum_congr; intro x _
  dsimp only [wt]
  have hstep : ((t + 1 : Nat) : Rat) / (M : Rat) - (t : Rat) / (M : Rat) = 1 / (M : Rat) := by
    rw [Rat.div_def, Rat.div_def, Rat.div_def]
    have hnat : ((t + 1 : Nat) : Rat) = (t : Rat) + 1 := by grind
    rw [hnat]; grind
  have ha : (1 - ((t + 1 : Nat) : Rat) / (M : Rat)) - (1 - (t : Rat) / (M : Rat)) =
      -(1 / (M : Rat)) := by grind
  have hb : (((1 - ((t + 1 : Nat) : Rat) / (M : Rat)) * w0 x +
              ((t + 1 : Nat) : Rat) / (M : Rat) * w1 x) * f x -
             ((1 - (t : Rat) / (M : Rat)) * w0 x + (t : Rat) / (M : Rat) * w1 x) * f x) =
            (((1 - ((t + 1 : Nat) : Rat) / (M : Rat)) - (1 - (t : Rat) / (M : Rat))) * w0 x +
             (((t + 1 : Nat) : Rat) / (M : Rat) - (t : Rat) / (M : Rat)) * w1 x) * f x := by grind
  rw [hb, ha, hstep]; grind

/-- Headline 37: Unified two-channel finite-lattice RG step decomposition:
    comparing `E_{mu_fine}[F ∘ Q]` with `E_{mu_coarse}[F]` via small-field domain `S`
    on the coarse space splits cleanly into:
    (i) sharp oscillation truncation errors on `mu_eff = Q_* mu_fine` and `mu_coarse`, plus
    (ii) conditioned small-field comparison `|E_{mu_eff|S}[F] - E_{mu_coarse|S}[F]|`. -/
theorem rg_step_two_channel_bound (n m : Nat) (Q : Nat → Nat)
    (muFine muCoarse F : Nat → Rat) (S : Nat → Prop) [DecidablePred S] (lo hi : Rat)
    (hQ : ∀ x, x < n → Q x < m)
    (hFine_nn : ∀ x, x < n → 0 ≤ muFine x) (hFine_mass : rsum n muFine = 1)
    (hCoarse_nn : ∀ y, y < m → 0 ≤ muCoarse y) (hCoarse_mass : rsum m muCoarse = 1)
    (hS_eff : 0 < eventMass m (push n Q muFine) S)
    (hS_coarse : 0 < eventMass m muCoarse S)
    (hF : ∀ y, y < m → lo ≤ F y ∧ F y ≤ hi) :
    let muEff := push n Q muFine
    qabs (expect n muFine (fun x => F (Q x)) - expect m muCoarse F) ≤
      (hi - lo) * ((1 - eventMass m muEff S) + (1 - eventMass m muCoarse S)) +
      qabs (expect m (condWeight m muEff S) F - expect m (condWeight m muCoarse S) F) := by
  intro muEff
  have hpush : expect m muEff F = expect n muFine (fun x => F (Q x)) :=
    expect_push n m Q muFine F hQ
  rw [← hpush]
  have hEff_nn : ∀ y, y < m → 0 ≤ muEff y := fun y _ => push_nonneg n Q muFine hFine_nn y
  have hEff_mass : rsum m muEff = 1 := by
    dsimp only [muEff]
    rw [push_mass n m Q muFine hQ, hFine_mass]
  have htr1 := truncation_error_le_osc m muEff F S lo hi hEff_nn hEff_mass hS_eff hF
  have htr2 := truncation_error_le_osc m muCoarse F S lo hi hCoarse_nn hCoarse_mass hS_coarse hF
  have htri1 := qabs_sub_le (expect m muEff F) (expect m (condWeight m muEff S) F) (expect m muCoarse F)
  have htri2 := qabs_sub_le (expect m (condWeight m muEff S) F)
    (expect m (condWeight m muCoarse S) F) (expect m muCoarse F)
  have hsym := qabs_sub_comm (expect m (condWeight m muCoarse S) F) (expect m muCoarse F)
  grind

end BlockedRGCauchy
