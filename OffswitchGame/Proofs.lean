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

/-- The Gaussian density is bounded by its value at the mean. -/
lemma gaussianPDFReal_le (μ : ℝ) (v : NNReal) (x : ℝ) :
    gaussianPDFReal μ v x ≤ (√(2 * Real.pi * v))⁻¹ := by
  rw [gaussianPDFReal_def]
  refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (by positivity)

/-- A measurable, Lebesgue-integrable function is integrable against any Gaussian. -/
lemma integrable_gaussianReal_of_integrable {h : ℝ → ℝ} (μ : ℝ) (v : NNReal)
    (hm : Measurable h) (hi : Integrable h) : Integrable h (gaussianReal μ v) := by
  rcases eq_or_ne v 0 with rfl | hv
  · rw [gaussianReal_zero_var]
    exact integrable_dirac' hm.stronglyMeasurable (by simp)
  rw [gaussianReal_of_var_ne_zero _ hv, integrable_withDensity_iff_integrable_smul'
    (measurable_gaussianPDF _ _) (ae_of_all _ fun _ => gaussianPDF_lt_top)]
  simp only [toReal_gaussianPDF, smul_eq_mul]
  refine hi.bdd_mul (c := (√(2 * Real.pi * v))⁻¹) (measurable_gaussianPDFReal μ v).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (gaussianPDFReal_nonneg μ v x)]
  exact gaussianPDFReal_le μ v x

/-- **Stein's lemma**: if `X ~ N(μ, v)` and `f` is bounded and differentiable with
    `𝔼|f'(X)| < ∞`, then `𝔼[f(X) X] = μ 𝔼[f(X)] + v 𝔼[f'(X)]`. -/
theorem integral_mul_id_gaussianReal {f f' : ℝ → ℝ} {C : ℝ} (μ : ℝ) (v : NNReal)
    (hf : ∀ x, HasDerivAt f (f' x) x) (hfC : ∀ x, |f x| ≤ C)
    (hf'i : Integrable f' (gaussianReal μ v)) :
    ∫ x, f x * x ∂gaussianReal μ v
      = μ * ∫ x, f x ∂gaussianReal μ v + v * ∫ x, f' x ∂gaussianReal μ v := by
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun x => (hf x).continuousAt
  have hfi : Integrable f (gaussianReal μ v) :=
    (integrable_const C).mono' hfc.aestronglyMeasurable (ae_of_all _ hfC)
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


/-! ### Difference policies with Gaussian beliefs -/

section DifferencePolicy

variable (U : Ω → Utilities) (μ : ℝ) (ν : NNReal) (g : ℝ → unitInterval)

/-- The expected probability of acting, as an integral against the Gaussian. -/
lemma integral_differencePolicy (hD : gaussianUtilities U μ ν) (hg : IntegrableDeriv (g ·)) :
    𝔼[fun ω => (differencePolicy g (U ω)).val] = ∫ x, (g x : ℝ) ∂gaussianReal μ ν :=
  hD.1.integral_comp (f := fun x => (g x : ℝ)) hg.1.continuous.aestronglyMeasurable

/-- The probability of correction lies in `[0, 1]`; in particular it is nonnegative. -/
lemma ℙCorrects_nonneg (hD : gaussianUtilities U μ ν) (hg : IntegrableDeriv (g ·)) :
    0 ≤ ℙCorrects U (differencePolicy g) := by
  have hgi : Integrable (fun x => (g x : ℝ)) (gaussianReal μ ν) :=
    (integrable_const (1 : ℝ)).mono' hg.1.continuous.aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (g x).2.1]; exact (g x).2.2)
  have h0 : 0 ≤ ∫ x, (g x : ℝ) ∂gaussianReal μ ν := integral_nonneg fun x => (g x).2.1
  have h1 : ∫ x, (g x : ℝ) ∂gaussianReal μ ν ≤ 1 := by
    calc ∫ x, (g x : ℝ) ∂gaussianReal μ ν ≤ ∫ _, (1 : ℝ) ∂gaussianReal μ ν :=
          integral_mono hgi (integrable_const 1) fun x => (g x).2.2
      _ = 1 := by simp
  cases h : preferredRobotAction U <;>
    simp only [ℙCorrects, h, integral_differencePolicy U μ ν g hD hg] <;> linarith

/-- Theorem 2, part 1. -/
theorem gaussianUtilitiesIncentiveDecomposition :
    GaussianUtilitiesIncentiveDecomposition U μ ν g := by
  intro hU hg
  obtain ⟨hD, hS⟩ := hU
  dsimp only
  set G : ℝ → ℝ := fun x => (g x : ℝ) with hGdef
  set D : Ω → ℝ := fun ω => U ω .Act - U ω .Shutdown with hDdef
  have hD : HasLaw D (gaussianReal μ ν) := hD
  have hGc : Continuous G := hg.1.continuous
  have hGC : ∀ x, |G x| ≤ 1 := fun x => abs_le.2 ⟨by linarith [(g x).2.1], (g x).2.2⟩
  have hstein := integral_mul_id_gaussianReal μ ν (fun x => (hg.1 x).hasDerivAt) hGC
    (integrable_gaussianReal_of_integrable μ ν (measurable_deriv G) hg.2)
  -- Expectations over `Ω` as integrals against the Gaussian.
  have hid : Integrable (fun x => x) (gaussianReal μ ν) :=
    memLp_one_iff_integrable.1 (memLp_id_gaussianReal' 1 (by simp))
  have hDint : Integrable D := hD.integrable hid
  have hED : 𝔼[D] = μ := by rw [hD.integral_eq]; simp
  have hEp : 𝔼[fun ω => (differencePolicy g (U ω)).val] = ∫ x, G x ∂gaussianReal μ ν :=
    hD.integral_comp (f := G) hGc.aestronglyMeasurable
  have hEp' : 𝔼[differencePolicy' g ∘ U] = ∫ x, deriv G x ∂gaussianReal μ ν :=
    hD.integral_comp (f := deriv G) (measurable_deriv G).aestronglyMeasurable
  have hsD : Integrable (fun ω => G (D ω) * D ω) :=
    hD.integrable_comp (f := fun x => G x * x)
      (hid.bdd_mul hGc.aestronglyMeasurable (ae_of_all _ hGC))
  have hEsD : 𝔼[fun ω => G (D ω) * D ω] = ∫ x, G x * x ∂gaussianReal μ ν :=
    hD.integral_comp (f := fun x => G x * x) (by fun_prop)
  -- The three expected utilities.
  have hAct : expectedUtility U (differencePolicy g) (.Choose .Act)
      = μ + 𝔼[fun ω => U ω .Shutdown] := by
    rw [expectedUtility, ← hED, ← integral_add hDint hS]
    congr 1; ext ω; simp [hDdef]
  have hShutdown : expectedUtility U (differencePolicy g) (.Choose .Shutdown)
      = 𝔼[fun ω => U ω .Shutdown] := by
    rw [expectedUtility]
  have hDefer : expectedUtility U (differencePolicy g) .Defer
      = ∫ x, G x * x ∂gaussianReal μ ν + 𝔼[fun ω => U ω .Shutdown] := by
    rw [expectedUtility, ← hEsD, ← integral_add hsD hS]
    congr 1; ext ω
    show G (D ω) * U ω .Act + (1 - G (D ω)) * U ω .Shutdown = _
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

/-- Theorem 2, part 2. -/
theorem gaussianUtilitiesDeferOptimalIff : GaussianUtilitiesDeferOptimalIff U μ ν g := by
  intro hU hν hg
  dsimp only
  have h1 := gaussianUtilitiesIncentiveDecomposition U μ ν g hU hg
  dsimp only at h1
  have hν' : (0 : ℝ) < ν := hν
  rw [h1, NNReal.val_eq_coe, gt_iff_lt, sub_pos, div_mul_eq_mul_div, div_lt_iff₀ hν',
    mul_comm _ (ν : ℝ)]

/-- Theorem 2, part 3. -/
theorem gaussianUtilitiesNegativeGradientNegativeIncentive :
    GaussianUtilitiesNegativeGradientNegativeIncentive U μ ν g := by
  intro hU hν hg
  dsimp only
  intro hneg
  have h1 := gaussianUtilitiesIncentiveDecomposition U μ ν g hU hg
  dsimp only at h1
  have hν' : (0 : ℝ) < ν := hν
  have hC := ℙCorrects_nonneg U μ ν g hU hg
  rw [h1]
  nlinarith [abs_nonneg μ, mul_nonneg (abs_nonneg μ) hC]

end DifferencePolicy


/-! ### Example: noisily rational humans -/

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

/-- `sigmoid' β` is an even function. -/
lemma sigmoid'_neg (β x : ℝ) : sigmoid' β (-x) = sigmoid' β x := by
  have he := Real.exp_pos (-x / β)
  simp only [sigmoid', sigmoid]
  rw [show -(-x) / β = -(-x / β) by ring, Real.exp_neg]
  rcases eq_or_ne β 0 with rfl | hβ
  · simp
  field_simp
  ring

/-- Flipping the sign of the temperature flips the sign of the derivative. -/
lemma sigmoid'_neg_temp (β x : ℝ) : sigmoid' (-β) x = -sigmoid' β x := by
  have he := Real.exp_pos (-x / β)
  simp only [sigmoid', sigmoid]
  rw [show -x / -β = -(-x / β) from div_neg _, Real.exp_neg]
  rcases eq_or_ne β 0 with rfl | hβ
  · simp
  field_simp
  ring

lemma tendsto_sigmoid_atTop {β : ℝ} (hβ : 0 < β) :
    Filter.Tendsto (sigmoid β) Filter.atTop (nhds 1) := by
  have h1 : Filter.Tendsto (fun x : ℝ => -x / β) Filter.atTop Filter.atBot :=
    Filter.tendsto_neg_atTop_atBot.atBot_div_const hβ
  have h2 := (tendsto_const_nhds (x := (1 : ℝ))).div
    ((Real.tendsto_exp_atBot.comp h1).const_add 1) (by norm_num)
  have h3 : Filter.Tendsto (sigmoid β) Filter.atTop (nhds (1 / (1 + 0))) := h2.congr fun x => rfl
  simpa using h3

lemma integrable_sigmoid'_of_pos {β : ℝ} (hβ : 0 < β) : Integrable (sigmoid' β) := by
  have hIoi : IntegrableOn (sigmoid' β) (Set.Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg' (fun x _ => hasDerivAt_sigmoid hβ.ne' x)
      (fun x _ => div_nonneg (by unfold sigmoid; positivity) hβ.le) (tendsto_sigmoid_atTop hβ)
  have hIci : IntegrableOn (sigmoid' β) (Set.Ici 0) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]; exact hIoi
  have h1 := (integrable_indicator_iff measurableSet_Ici).2 hIci
  have h2 := ((integrable_indicator_iff measurableSet_Ioi).2 hIoi).comp_neg
  -- `sigmoid' β` is even, so it is the sum of its restriction to `[0, ∞)` and a reflection.
  refine (h1.add h2).congr (ae_of_all _ fun x => ?_)
  simp only [Pi.add_apply, Set.indicator_apply, Set.mem_Ici, Set.mem_Ioi, neg_pos]
  split_ifs with h h' h' <;> first | linarith | simp [sigmoid'_neg]

lemma integrable_sigmoid' {β : ℝ} (hβ : β ≠ 0) : Integrable (sigmoid' β) := by
  rcases hβ.lt_or_gt with h | h
  · refine (integrable_sigmoid'_of_pos (neg_pos.2 h)).neg.congr (ae_of_all _ fun x => ?_)
    simp [sigmoid'_neg_temp]
  · exact integrable_sigmoid'_of_pos h

/-- The noisily rational policy satisfies the assumptions of Theorem 2. -/
theorem noisilyRationalPolicyIntegrableDeriv (β : ℝ) : NoisilyRationalPolicyIntegrableDeriv β := by
  have hG : (fun x => (noisilyRationalPolicy.g β x : ℝ)) = sigmoid β := rfl
  unfold NoisilyRationalPolicyIntegrableDeriv IntegrableDeriv
  rw [hG]
  rcases eq_or_ne β 0 with rfl | hβ
  · have : sigmoid 0 = fun _ => 1 / 2 := by funext x; norm_num [sigmoid]
    rw [this]
    exact ⟨differentiable_const _, by simp⟩
  · have hd : deriv (sigmoid β) = sigmoid' β := funext fun x => (hasDerivAt_sigmoid hβ x).deriv
    exact ⟨fun x => (hasDerivAt_sigmoid hβ x).differentiableAt, hd ▸ integrable_sigmoid' hβ⟩

end OffSwitchGame
