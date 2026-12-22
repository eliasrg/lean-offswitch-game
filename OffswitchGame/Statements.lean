import Mathlib.Probability.Distributions.Gaussian.Real

noncomputable section

namespace OffSwitchGame
open MeasureTheory ProbabilityTheory


--- Basic definitions ---

/-- A robot can take a certain action, or it can shut down. -/
inductive Action where
  | Act
  | Shutdown

/-- Acting and shutting down each have utilities. -/
abbrev Utilities := Action → ℝ

/-- The robot can choose an action itself, or defer to a human. -/
inductive RobotAction where
  | Choose (_ : Action)
  | Defer

/-- A human knows the utilities, and calculates a probability to act if deferred to. -/
abbrev HumanPolicy := Utilities → unitInterval

/-- A rational human acts exactly if the utility is larger than shutting down. -/
def rationalPolicy : HumanPolicy :=
  λ U => if U .Act ≥ U .Shutdown then 1 else 0

/-- Policy π is rational at utilities u if it agrees with the
    standard rational policy except possibly if the utilities are tied. -/
def isRationalAt (π : HumanPolicy) (u : Utilities) : Prop :=
  (u .Shutdown < u .Act → π u = 1) ∧ (u .Act < u .Shutdown → π u = 0)

/-- The expected utility from deferring, given a human policy. -/
abbrev deferUtility (π : HumanPolicy) (u : Utilities) : ℝ :=
  (π u).val * u .Act + (1 - (π u).val) * u .Shutdown

/- The utilities are drawn from a probability distribution, representing the
   robot's uncertainty about the human's preferences. -/
variable {Ω : Type*} [MeasureSpace Ω]

/-- The expected utility of a robot action. -/
def expectedUtility (U : Ω → Utilities) (π : HumanPolicy) : RobotAction → ℝ
  | .Choose a => 𝔼[λ ω => U ω a]
  | .Defer => 𝔼[λ ω => deferUtility π (U ω)]

/-- The incentive to defer is the difference in expected utility
    between deferring and the next best choice. -/
def incentiveToDefer (U : Ω → Utilities) (π : HumanPolicy) : ℝ :=
  expectedUtility U π .Defer
  - max (expectedUtility U π <| .Choose .Act)
        (expectedUtility U π <| .Choose .Shutdown)


--- Rational human policies ---

/-- Theorem 1.1:
    For a rational human, the incentive to defer is nonnegative. -/
def OptimalNonnegativeIncentive : Prop :=
  ∀ U : Ω → Utilities, (∀ a, Integrable (U · a)) →
  0 ≤ incentiveToDefer U rationalPolicy

/-- Theorem 1.2:
    For a rational human, if ℙ[U .Act > U .Shutdown] and ℙ[U .Shutdown > U .Act]
    are both positive, then the incentive to defer is positive. -/
def OptimalPositiveIncentive : Prop :=
  ∀ U : Ω → Utilities, (∀ a, Integrable (U · a)) →
  0 < ℙ {ω | U ω .Shutdown < U ω .Act} →
  0 < ℙ {ω | U ω .Act < U ω .Shutdown} →
  0 < incentiveToDefer U rationalPolicy

/-- Corollary 1, part 1:
    For a robot with complete knowledge about utilities,
    there is never an incentive to defer. -/
def CertainRobotNonpositiveIncentive : Prop :=
  ∀ (U : Ω → Utilities) (π : HumanPolicy) (u : Action → ℝ),
  (∀ᵐ ω, U ω = u) → incentiveToDefer U π ≤ 0

/-- Corollary 1, part 2:
    A robot with complete knowledge about utilities
    is indifferent to deferring if and only if the human is rational
    at that set of utilities. -/
def CertainRobotZeroIffRational : Prop :=
  ∀ (U : Ω → Utilities) (π : HumanPolicy) (u : Action → ℝ),
  IsProbabilityMeasure (ℙ : Measure Ω) →
  (∀ᵐ ω, U ω = u) → (incentiveToDefer U π = 0 ↔ isRationalAt π u)


--- Allowing for suboptimal human decisions ---

/-- The robot's belief about the difference of the utilities follows a Gaussian distribution,
    and each utility follows an integrable distribution. -/
def gaussianUtilities (U : Ω → Utilities) (μ : ℝ) (ν : NNReal) : Prop :=
  HasLaw (λ ω => U ω .Act - U ω .Shutdown) (gaussianReal μ ν)
  ∧ Integrable (U · .Shutdown)

/-- The action preferred by the robot, given its belief about the utilities. -/
def preferredRobotAction (U : Ω → Utilities) : Action :=
  if 𝔼[λ ω => U ω .Act] ≥ 𝔼[λ ω => U ω .Shutdown] then .Act else .Shutdown

/-- The probability that the human's and robot's choices of action disagree. -/
def ℙCorrects (U : Ω → Utilities) (π : HumanPolicy) : ℝ :=
  match preferredRobotAction U with
  | .Act => 1 - 𝔼[λ ω => (π (U ω)).val]
  | .Shutdown => 𝔼[λ ω => (π (U ω)).val]

/-- A policy depending only on the difference `u Act - u Shutdown`. -/
def differencePolicy (g : ℝ → unitInterval) : HumanPolicy :=
  λ u => g (u .Act - u .Shutdown)

/-- The derivative `g'(u Act - u Shutdown)` of a difference policy. -/
def differencePolicy' (g : ℝ → unitInterval) : Utilities → ℝ :=
  λ u => deriv (g ·) (u .Act - u .Shutdown)

/-- A differentiable function with integrable derivative. -/
def IntegrableDeriv (f : ℝ → ℝ) : Prop :=
  Differentiable ℝ f ∧ Integrable (deriv f)

/-- Theorem 2, part 1 -/
def GaussianUtilitiesIncentiveDecomposition
  (U : Ω → Utilities) (μ : ℝ) (ν : NNReal) (g : ℝ → unitInterval) : Prop :=
    gaussianUtilities U μ ν →
    IntegrableDeriv (g ·) →
    let π := differencePolicy g
    let π' := differencePolicy' g
    incentiveToDefer U π = ν * 𝔼[π' ∘ U] - abs μ * ℙCorrects U π

/-- Theorem 2, part 2 -/
def GaussianUtilitiesDeferOptimalIff
  (U : Ω → Utilities) (μ : ℝ) (ν : NNReal) (g : ℝ → unitInterval) : Prop :=
    gaussianUtilities U μ ν →
    ν > 0 →
    IntegrableDeriv (g ·) →
    let π := differencePolicy g
    let π' := differencePolicy' g
    abs μ / ν.val * ℙCorrects U π < 𝔼[π' ∘ U] ↔ incentiveToDefer U π > 0

/-- Theorem 2, part 3 -/
def GaussianUtilitiesNegativeGradientNegativeIncentive
  (U : Ω → Utilities) (μ : ℝ) (ν : NNReal) (g : ℝ → unitInterval) : Prop :=
    gaussianUtilities U μ ν →
    ν > 0 →
    IntegrableDeriv (g ·) →
    let π := differencePolicy g
    let π' := differencePolicy' g
    𝔼[π' ∘ U] < 0 → incentiveToDefer U π < 0


--- Example: noisily rational human policies ---

def noisilyRationalPolicy.g (β : ℝ) (x : ℝ) : unitInterval where
  val := 1 / (1 + Real.exp (-x / β))
  property := by
    have := Real.exp_pos (-x / β)
    refine ⟨by positivity, ?_⟩
    rw [div_le_one (by positivity)]
    linarith

/-- The noisily rational policy. -/
def noisilyRationalPolicy (β : ℝ) : HumanPolicy :=
  differencePolicy (noisilyRationalPolicy.g β)

/-- The noisily rational policy satisfies the assumptions of theorem 2. -/
def NoisilyRationalPolicyIntegrableDeriv (β : ℝ) : Prop :=
  IntegrableDeriv (noisilyRationalPolicy.g β ·)
