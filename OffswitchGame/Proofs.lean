import OffswitchGame.Statements

noncomputable section

namespace OffSwitchGame
open MeasureTheory ProbabilityTheory

variable {Ω : Type*} [MeasureSpace Ω]

/-- Deferring to a rational human yields the better of the two utilities pointwise. -/
lemma rationalPolicy_value (u : Utilities) :
    let p := (rationalPolicy u).val
    p * u .Act + (1 - p) * u .Shutdown = max (u .Act) (u .Shutdown) := by
  simp only [rationalPolicy]
  split_ifs with h
  · simp [max_eq_left h]
  · simp [max_eq_right (le_of_not_ge h)]

/-- Theorem 1.1: for a rational human, the incentive to defer is nonnegative.
    (This holds for any measure, not just probability measures.) -/
theorem optimalNonnegativeIncentive : OptimalNonnegativeIncentive (Ω := Ω) := by
  intro U hU
  unfold incentiveToDefer expectedUtility
  simp only [rationalPolicy_value, sub_nonneg]
  have hmax : Integrable (fun ω => max (U ω .Act) (U ω .Shutdown)) :=
    (hU .Act).sup (hU .Shutdown)
  exact max_le
    (integral_mono (hU _) hmax fun ω => le_max_left _ _)
    (integral_mono (hU _) hmax fun ω => le_max_right _ _)

/-- If `f ≤ g` pointwise and `f < g` on a set of positive measure, then `∫ f < ∫ g`. -/
lemma integral_lt_of_le_of_measure_lt_pos {f g : Ω → ℝ} (hf : Integrable f) (hg : Integrable g)
    (hle : ∀ ω, f ω ≤ g ω) (hlt : 0 < ℙ {ω | f ω < g ω}) : 𝔼[f] < 𝔼[g] := by
  rw [← sub_pos, ← integral_sub hg hf,
    integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun ω => sub_nonneg.2 (hle ω)) (hg.sub hf)]
  convert hlt using 2
  ext ω
  simp only [Function.mem_support, Set.mem_ofPred_eq, sub_ne_zero]
  exact ⟨fun h => lt_of_le_of_ne (hle ω) (Ne.symm h), fun h => ne_of_gt h⟩

/-- Theorem 1.2: for a rational human, if the human's choice matters with positive
    probability in both directions, then the incentive to defer is positive.
    (This holds for any measure, not just probability measures.) -/
theorem optimalPositiveIncentive : OptimalPositiveIncentive (Ω := Ω) := by
  intro U hU hAct hShutdown
  unfold incentiveToDefer expectedUtility
  simp only [rationalPolicy_value, sub_pos]
  have hmax : Integrable (fun ω => max (U ω .Act) (U ω .Shutdown)) :=
    (hU .Act).sup (hU .Shutdown)
  apply max_lt
  · refine integral_lt_of_le_of_measure_lt_pos (hU _) hmax (fun ω => le_max_left _ _) ?_
    simpa [lt_max_iff] using hShutdown
  · refine integral_lt_of_le_of_measure_lt_pos (hU _) hmax (fun ω => le_max_right _ _) ?_
    simpa [lt_max_iff] using hAct

/-- If the utilities are almost surely `u`, the incentive to defer is the
    known-utility incentive, scaled by the total mass of the measure. -/
lemma incentiveToDefer_of_ae_eq (U : Ω → Utilities) (π : HumanPolicy) (u : Utilities)
    (h : ∀ᵐ ω, U ω = u) :
    incentiveToDefer U π =
      (ℙ : Measure Ω).real Set.univ * (deferUtility π u - max (u .Act) (u .Shutdown)) := by
  have hChoose : ∀ a, expectedUtility U π (.Choose a) = (ℙ : Measure Ω).real Set.univ * u a :=
    fun a => by
      rw [expectedUtility, integral_congr_ae (g := fun _ => u a) (h.mono fun ω hω => by simp [hω]),
        integral_const, smul_eq_mul]
  have hDefer : expectedUtility U π .Defer = (ℙ : Measure Ω).real Set.univ * deferUtility π u := by
    rw [expectedUtility, integral_congr_ae (g := fun _ => deferUtility π u)
        (h.mono fun ω hω => by simp [hω, deferUtility]),
      integral_const, smul_eq_mul]
  rw [incentiveToDefer, hChoose, hChoose, hDefer, ← mul_max_of_nonneg _ _ measureReal_nonneg,
    ← mul_sub]

/-- With known utilities, the incentive to defer to the human is zero exactly when
    the human's probability of acting is optimal for those utilities. -/
lemma deferUtility_sub_max_eq_zero_iff (p a s : ℝ) :
    p * a + (1 - p) * s - max a s = 0 ↔ (s < a → p = 1) ∧ (a < s → p = 0) := by
  rcases lt_trichotomy a s with h | rfl | h
  · rw [max_eq_right h.le]
    refine ⟨fun e => ⟨fun h' => absurd h' (not_lt.2 h.le), fun _ => ?_⟩,
      fun ⟨_, hp⟩ => by rw [hp h]; ring⟩
    have : p * (a - s) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 h.ne)
  · simp only [max_self, lt_irrefl, IsEmpty.forall_iff, and_self, iff_true]
    ring
  · rw [max_eq_left h.le]
    refine ⟨fun e => ⟨fun _ => ?_, fun h' => absurd h' (not_lt.2 h.le)⟩,
      fun ⟨hp, _⟩ => by rw [hp h]; ring⟩
    have : (1 - p) * (s - a) = 0 := by linarith
    linarith [(mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 h.ne)]

/-- Corollary 1, part 1: for a robot with complete knowledge about utilities,
    there is never an incentive to defer.
    (This holds for any measure, not just probability measures.) -/
theorem certainRobotNonpositiveIncentive : CertainRobotNonpositiveIncentive (Ω := Ω) := by
  intro U π u h
  rw [incentiveToDefer_of_ae_eq U π u h]
  refine mul_nonpos_of_nonneg_of_nonpos measureReal_nonneg (sub_nonpos.2 ?_)
  obtain ⟨hp0, hp1⟩ := (π u).2
  have hA := le_max_left (u .Act) (u .Shutdown)
  have hS := le_max_right (u .Act) (u .Shutdown)
  unfold deferUtility
  nlinarith

/-- Corollary 1, part 2: a robot with complete knowledge about utilities
    is indifferent to deferring if and only if the human is rational. -/
theorem certainRobotZeroIffRational : CertainRobotZeroIffRational (Ω := Ω) := by
  intro U π u _ h
  rw [incentiveToDefer_of_ae_eq U π u h, probReal_univ, one_mul, deferUtility,
    deferUtility_sub_max_eq_zero_iff, isRationalAt, Set.Icc.coe_eq_one, Set.Icc.coe_eq_zero]


/-! ### Stein's lemma for real Gaussians -/

/-- **Stein's lemma**: if `X ~ N(μ, v)` and `f` is bounded with a bounded, continuous
    derivative `f'`, then `𝔼[f(X) X] = μ 𝔼[f(X)] + v 𝔼[f'(X)]`. -/
theorem integral_mul_id_gaussianReal {f f' : ℝ → ℝ} {C C' : ℝ} (μ : ℝ) (v : NNReal)
    (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : Continuous f')
    (hfC : ∀ x, |f x| ≤ C) (hf'C : ∀ x, |f' x| ≤ C') :
    ∫ x, f x * x ∂gaussianReal μ v
      = μ * ∫ x, f x ∂gaussianReal μ v + v * ∫ x, f' x ∂gaussianReal μ v := by
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun x => (hf x).continuousAt
  have hfi : Integrable f (gaussianReal μ v) :=
    (integrable_const C).mono' hfc.aestronglyMeasurable (ae_of_all _ hfC)
  have hf'i : Integrable f' (gaussianReal μ v) :=
    (integrable_const C').mono' hf'.aestronglyMeasurable (ae_of_all _ hf'C)
  have hid : Integrable (fun x => x) (gaussianReal μ v) :=
    memLp_one_iff_integrable.1 (memLp_id_gaussianReal' 1 (by simp))
  have hfx : Integrable (fun x => f x * x) (gaussianReal μ v) :=
    hid.bdd_mul hfc.aestronglyMeasurable (ae_of_all _ hfC)
  have hfxμ : Integrable (fun x => f x * (x - μ)) (gaussianReal μ v) := by
    refine (hfx.sub (hfi.mul_const μ)).congr (ae_of_all _ fun x => ?_)
    simp only [Pi.sub_apply]
    ring
  -- It suffices to show `𝔼[f(X) (X - μ)] = v 𝔼[f'(X)]`.
  suffices key : ∫ x, f x * (x - μ) ∂gaussianReal μ v = v * ∫ x, f' x ∂gaussianReal μ v by
    rw [← key, ← integral_const_mul, ← integral_add (hfi.const_mul μ) hfxμ]
    congr 1; ext x; ring
  rcases eq_or_ne v 0 with rfl | hv
  · simp [gaussianReal_zero_var]
  -- Rewrite as Lebesgue integrals against the density `φ`, and integrate by parts.
  rw [integral_gaussianReal_eq_integral_smul hv, integral_gaussianReal_eq_integral_smul hv]
  simp only [smul_eq_mul]
  have hv' : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hv
  have hφ : ∀ x, HasDerivAt (gaussianPDFReal μ v)
      (-((x - μ) / v) * gaussianPDFReal μ v x) x := by
    intro x
    simp only [gaussianPDFReal_def]
    convert ((((hasDerivAt_id x).sub_const μ).pow 2).neg.div_const (2 * (v : ℝ))).exp.const_mul
      (√(2 * Real.pi * v))⁻¹ using 1
    · ext y; simp
    · simp only [id, Pi.pow_apply, Pi.neg_apply]
      field_simp
      ring
  have toLebesgue : ∀ g : ℝ → ℝ, Integrable g (gaussianReal μ v) →
      Integrable (fun x => gaussianPDFReal μ v x * g x) := by
    intro g hg
    rw [gaussianReal_of_var_ne_zero _ hv, integrable_withDensity_iff_integrable_smul'
      (measurable_gaussianPDF _ _) (ae_of_all _ fun _ => gaussianPDF_lt_top)] at hg
    simpa [toReal_gaussianPDF] using hg
  have ibp := integral_mul_deriv_eq_deriv_mul_of_integrable (u := f) (u' := f')
    (v := gaussianPDFReal μ v) (v' := fun x => -((x - μ) / v) * gaussianPDFReal μ v x)
    (fun x _ => hf x) (fun x _ => hφ x)
    ((toLebesgue (fun x => -(f x * (x - μ)) / v) (hfxμ.neg.div_const (v : ℝ))).congr
      (ae_of_all _ fun x => by simp only [Pi.mul_apply]; field_simp))
    ((toLebesgue f' hf'i).congr (ae_of_all _ fun x => by simp only [Pi.mul_apply]; ring))
    ((toLebesgue f hfi).congr (ae_of_all _ fun x => by simp only [Pi.mul_apply]; ring))
  calc ∫ x, gaussianPDFReal μ v x * (f x * (x - μ))
      = -v * ∫ x, f x * (-((x - μ) / v) * gaussianPDFReal μ v x) := by
        rw [← integral_const_mul]
        congr 1; ext x; field_simp
    _ = v * ∫ x, gaussianPDFReal μ v x * f' x := by
        rw [ibp]
        simp only [mul_comm (f' _), neg_mul, mul_neg, neg_neg]


/-! ### Noisily rational humans with Gaussian beliefs -/

/-- The sigmoid with temperature `β`, as a function of the utility difference. -/
def sigmoid (β x : ℝ) : ℝ := 1 / (1 + Real.exp (-x / β))

/-- The derivative of `sigmoid β`. -/
def sigmoid' (β x : ℝ) : ℝ := Real.exp (-x / β) * sigmoid β x ^ 2 / β

lemma hasDerivAt_sigmoid {β : ℝ} (hβ : β ≠ 0) (x : ℝ) :
    HasDerivAt (sigmoid β) (sigmoid' β x) x := by
  have he := Real.exp_pos (-x / β)
  have hg : HasDerivAt (fun x => 1 + Real.exp (-x / β)) (Real.exp (-x / β) * (-1 / β)) x := by
    simpa using (((hasDerivAt_id x).neg.div_const β).exp.const_add 1)
  have hd := (hasDerivAt_const x (1 : ℝ)).div hg (by positivity)
  rw [show sigmoid β = fun x => 1 / (1 + Real.exp (-x / β)) from rfl]
  convert hd using 1
  simp only [sigmoid', sigmoid]
  field_simp
  ring

lemma continuous_sigmoid (β : ℝ) : Continuous (sigmoid β) :=
  continuous_const.div (continuous_const.add (Real.continuous_exp.comp (continuous_neg.div_const β)))
    fun x => (by positivity : (0 : ℝ) < 1 + Real.exp (-x / β)).ne'

lemma continuous_sigmoid' (β : ℝ) : Continuous (sigmoid' β) :=
  ((Real.continuous_exp.comp (continuous_neg.div_const β)).mul
    ((continuous_sigmoid β).pow 2)).div_const β

lemma abs_sigmoid_le_one (β x : ℝ) : |sigmoid β x| ≤ 1 := by
  have he := Real.exp_pos (-x / β)
  unfold sigmoid
  rw [abs_of_pos (by positivity), div_le_one (by positivity)]
  linarith

lemma abs_sigmoid'_le {β : ℝ} (hβ : 0 < β) (x : ℝ) : |sigmoid' β x| ≤ 1 / β := by
  have he := Real.exp_pos (-x / β)
  unfold sigmoid' sigmoid
  rw [abs_of_nonneg (by positivity)]
  apply div_le_div_of_nonneg_right _ hβ.le
  rw [div_pow, one_pow, mul_one_div, div_le_one (by positivity)]
  nlinarith

/-- Theorem 2, part 1. -/
theorem gaussianUtilitiesIncentive (U : Ω → Utilities) (μ : ℝ) (ν : NNReal) (β : ℝ) :
    GaussianUtilitiesIncentiveDecomposition U μ ν β := by
  intro hD hS hβ
  dsimp only
  set D : Ω → ℝ := fun ω => U ω .Act - U ω .Shutdown with hDdef
  have hD : HasLaw D (gaussianReal μ ν) := hD
  have hsc := continuous_sigmoid β
  have hstein := integral_mul_id_gaussianReal μ ν (hasDerivAt_sigmoid hβ.ne')
    (continuous_sigmoid' β) (abs_sigmoid_le_one β) (abs_sigmoid'_le hβ)
  -- Expectations over `Ω` as integrals against the Gaussian.
  have hid : Integrable (fun x => x) (gaussianReal μ ν) :=
    memLp_one_iff_integrable.1 (memLp_id_gaussianReal' 1 (by simp))
  have hDint : Integrable D := hD.integrable hid
  have hED : 𝔼[D] = μ := by rw [hD.integral_eq]; simp
  have hEp : 𝔼[fun ω => (noisilyRationalPolicy β (U ω)).val] = ∫ x, sigmoid β x ∂gaussianReal μ ν :=
    hD.integral_comp (f := sigmoid β) hsc.aestronglyMeasurable
  have hEp' : 𝔼[noisilyRationalPolicy.p' β ∘ U] = ∫ x, sigmoid' β x ∂gaussianReal μ ν :=
    hD.integral_comp (f := sigmoid' β) (continuous_sigmoid' β).aestronglyMeasurable
  have hsD : Integrable (fun ω => sigmoid β (D ω) * D ω) :=
    hD.integrable_comp (f := fun x => sigmoid β x * x)
      (hid.bdd_mul hsc.aestronglyMeasurable (ae_of_all _ (abs_sigmoid_le_one β)))
  have hEsD : 𝔼[fun ω => sigmoid β (D ω) * D ω] = ∫ x, sigmoid β x * x ∂gaussianReal μ ν :=
    hD.integral_comp (f := fun x => sigmoid β x * x) (by fun_prop)
  -- The three expected utilities.
  have hAct : expectedUtility U (noisilyRationalPolicy β) (.Choose .Act)
      = μ + 𝔼[fun ω => U ω .Shutdown] := by
    rw [expectedUtility, ← hED, ← integral_add hDint hS]
    congr 1; ext ω; simp [hDdef]
  have hShutdown : expectedUtility U (noisilyRationalPolicy β) (.Choose .Shutdown)
      = 𝔼[fun ω => U ω .Shutdown] := by
    rw [expectedUtility]
  have hDefer : expectedUtility U (noisilyRationalPolicy β) .Defer
      = ∫ x, sigmoid β x * x ∂gaussianReal μ ν + 𝔼[fun ω => U ω .Shutdown] := by
    rw [expectedUtility, ← hEsD, ← integral_add hsD hS]
    congr 1; ext ω
    show sigmoid β (D ω) * U ω .Act + (1 - sigmoid β (D ω)) * U ω .Shutdown = _
    simp only [hDdef]
    ring
  have hpref : preferredRobotAction U = if 0 ≤ μ then .Act else .Shutdown := by
    unfold preferredRobotAction
    rw [← expectedUtility, ← expectedUtility, hAct, hShutdown]
    simp only [ge_iff_le, le_add_iff_nonneg_left]
  rw [incentiveToDefer, hAct, hShutdown, hDefer, hstein, hEp']
  rcases le_or_gt 0 μ with h | h
  · simp only [ℙCorrects, hpref, h, ↓reduceIte, hEp, abs_of_nonneg h]
    rw [max_eq_left (by linarith)]
    ring
  · simp only [ℙCorrects, hpref, not_le.2 h, ↓reduceIte, hEp, abs_of_neg h]
    rw [max_eq_right (by linarith)]
    ring

/-- Theorem 2, part 2: with positive variance, deferring is strictly optimal exactly when
    `|μ|/σ² · Pr(C) < 𝔼[π̇]`. -/
theorem gaussianUtilitiesDeferOptimalCondition (U : Ω → Utilities) (μ : ℝ) (ν : NNReal) (β : ℝ) :
    GaussianUtilitiesDeferOptimalIff U μ ν β := by
  intro hD hS hβ hν
  have h1 := gaussianUtilitiesIncentive U μ ν β hD hS hβ
  dsimp only at h1 ⊢
  have hν' : (0 : ℝ) < ν := hν
  rw [h1, NNReal.val_eq_coe, gt_iff_lt, sub_pos, div_mul_eq_mul_div, div_lt_iff₀ hν', mul_comm _ (ν : ℝ)]

/-- Theorem 2, part 3: `𝔼[π̇] < 0` forces a negative incentive. For the noisily rational
    policy this holds vacuously, since `π̇ > 0`. -/
theorem gaussianUtilitiesDeferOptimalNecessaryCondition
    (U : Ω → Utilities) (μ : ℝ) (ν : NNReal) (β : ℝ) :
    GaussianUtilitiesNegativeGradientNegativeIncentive U μ ν β := by
  intro _ _ hβ _ hneg
  refine absurd hneg (not_lt.2 (integral_nonneg fun ω => ?_))
  have := Real.exp_pos (-(U ω .Act - U ω .Shutdown) / β)
  simp only [Function.comp_apply, noisilyRationalPolicy.p']
  positivity

end OffSwitchGame
