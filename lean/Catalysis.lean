module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.GCongr

public section
noncomputable section
open Real Filter MeasureTheory
open scoped Topology
namespace Catalysis
abbrev lg := logb 2
def penalty (γ : ℝ) := lg ((γ^2)⁻¹)
lemma two : (1:ℝ) < 2 := by norm_num

/-- T models nonzero tensors up to local isomorphism, multiplication is tensor
product. Test Z D w γ records a shared-label target and its positive cosine. -/
structure Flats (T Ω : Type) [CommMonoid T] [MeasurableSpace Ω] where
  μ : Measure Ω
  prob : IsProbabilityMeasure μ
  restrict : T → T → Prop
  H : Ω → T → ℝ
  finite : ∀ X, Integrable (fun ω => H ω X) μ
  mono : ∀ X Y, restrict X Y → ∀ ω, H ω Y ≤ H ω X
  add : ∀ X Y ω, H ω (X*Y) = H ω X + H ω Y
  Test : T → ℝ → ℝ → ℝ → Prop
  atg84 : ∀ Z D w γ, Test Z D w γ → 0 < γ →
    w ≤ (∫ ω, H ω Z ∂μ) + D * penalty γ

variable {T Ω : Type} [CommMonoid T] [MeasurableSpace Ω] (F : Flats T Ω)
def avg (X : T) : ℝ := ∫ ω, F.H ω X ∂F.μ

theorem avgMono {X Y : T} (h : F.restrict X Y) : avg F Y ≤ avg F X :=
  integral_mono (F.finite Y) (F.finite X) (F.mono X Y h)

theorem avgAdd (X Y : T) : avg F (X*Y) = avg F X + avg F Y := by
  unfold avg
  simp_rw [F.add]
  exact integral_add (F.finite X) (F.finite Y)

theorem avgUpper (X : T) {P : ℝ} (h : ∀ ω, F.H ω X ≤ P) : avg F X ≤ P := by
  let _ := F.prob
  calc
    _ ≤ ∫ _ : Ω, P ∂F.μ := integral_mono (F.finite X) (integrable_const P) h
    _ = P := by simp

theorem avgOne : avg F 1 = 0 := by
  have h := avgAdd F 1 1
  rw [one_mul] at h
  linarith

theorem avgPow (X : T) (n : ℕ) : avg F (X^n) = n * avg F X := by
  induction n with
  | zero => simp [avgOne]
  | succ n ih => rw [pow_succ, avgAdd, ih, Nat.cast_succ]; ring

theorem avgProd {ι : Type} (s : Finset ι) (Z : ι → T) :
    avg F (∏ j ∈ s, Z j) = ∑ j ∈ s, avg F (Z j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [avgOne]
  | @insert j s hj ih => rw [Finset.prod_insert hj, Finset.sum_insert hj, avgAdd, ih]

theorem cancel {X K Z : T} {n : ℕ} (protocol : F.restrict (X^n*K) (Z*K)) :
    avg F Z ≤ n * avg F X := by
  have hh := avgMono F protocol
  rw [avgAdd, avgAdd, avgPow] at hh
  exact le_of_add_le_add_right hh

theorem monogamy {ι : Type} [Fintype ι] {X K : T} {n : ℕ}
    (Z : ι → T) (D w γ : ι → ℝ)
    (test : ∀ j, F.Test (Z j) (D j) (w j) (γ j)) (hg : ∀ j, 0 < γ j)
    (protocol : F.restrict (X^n*K) ((∏ j, Z j)*K)) :
    ∑ j, w j ≤ n * avg F X + ∑ j, D j * penalty (γ j) := by
  have hc := cancel F protocol
  rw [avgProd] at hc
  calc
    _ ≤ ∑ j, (avg F (Z j) + D j * penalty (γ j)) :=
      Finset.sum_le_sum fun j _ => F.atg84 _ _ _ _ (test j) (hg j)
    _ ≤ _ := by rw [Finset.sum_add_distrib]; gcongr

theorem budget {X K Z : T} {n m : ℕ} {D w γ : ℝ}
    (test : F.Test Z D (m*w) γ) (hg : 0 < γ)
    (protocol : F.restrict (X^n*K) (Z*K)) :
    m*w ≤ n * avg F X + D * penalty γ :=
  (F.atg84 _ _ _ _ test hg).trans (add_le_add (cancel F protocol) le_rfl)

theorem strongConverse {X K Z : T} {n m : ℕ} {D w γ : ℝ}
    (hn : 0 < n) (hD : 0 < D) (test : F.Test Z D (m*w) γ)
    (hg : 0 ≤ γ) (protocol : F.restrict (X^n*K) (Z*K)) :
    γ ≤ (2:ℝ)^(- (n:ℝ)/(2*D) * ((m:ℝ)/n * w - avg F X)) := by
  rcases hg.eq_or_lt with h|hg
  · rw [← h]; positivity
  have b := budget F test hg protocol
  unfold penalty lg at b
  rw [logb_inv, logb_pow] at b
  push_cast at b
  rw [← logb_le_iff_le_rpow two hg, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  have eq : -(n:ℝ) * ((m:ℝ)/n*w - avg F X) = n*avg F X-m*w := by field_simp; ring
  rw [eq]
  linarith

theorem exponentNegative {n m : ℕ} {D w H : ℝ}
    (hn : 0 < n) (hD : 0 < D) (hw : 0 < w) (rate : H/w < (m:ℝ)/n) :
    -(n:ℝ)/(2*D) * ((m:ℝ)/n*w-H) < 0 :=
  mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by simp [hn]) (by positivity))
    (sub_pos.mpr ((div_lt_iff₀ hw).mp rate))

/-- Subexponential overlap is expressed as penalty per input tending to zero. -/
theorem rateCeiling (X : T) (K Z : ℕ → T) (m : ℕ → ℕ) (γ : ℕ → ℝ)
    {D w P : ℝ} (hw : 0 < w)
    (hP : ∀ ω, F.H ω X ≤ P)
    (protocol : ∀ n, 0 < n → F.restrict (X^n*K n) (Z n*K n))
    (tests : ∀ n, 0 < n → F.Test (Z n) D (m n*w) (γ n))
    (hg : ∀ n, 0 < n → 0 < γ n)
    (subexp : Tendsto (fun n => penalty (γ n) / n) atTop (𝓝 0)) :
    limsup (fun n => (m n:ℝ)/n) atTop ≤ avg F X/w ∧ avg F X/w ≤ P/w := by
  refine ⟨?_, div_le_div_of_nonneg_right (avgUpper F X hP) hw.le⟩
  have hu : Tendsto (fun n => (avg F X + D * (penalty (γ n) / n))/w)
      atTop (𝓝 (avg F X / w)) := by
    simpa using ((subexp.const_mul D).const_add (avg F X)).div_const w
  have he : ∀ᶠ n : ℕ in atTop, (m n:ℝ)/n ≤ (avg F X + D * (penalty (γ n)/n))/w := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have b := budget F (tests n hn) (hg n hn) (protocol n hn)
    field_simp
    linarith
  exact (limsup_le_limsup he (isCoboundedUnder_le_of_le atTop
    (x := (0:ℝ)) (fun n => by positivity)) hu.isBoundedUnder_le).trans_eq hu.limsup_eq

def squareCap (d : ℝ) := 1/√2 + 1/(√2 * lg d)
theorem square {d H : ℝ} (hd : 1 < d) (hu : H ≤ 2*lg d+2) :
    H/(2*√2*lg d) ≤ squareCap d := by
  have hp : 0 < lg d := logb_pos two hd
  unfold squareCap
  calc
    _ ≤ (2*lg d+2)/(2*√2*lg d) := by gcongr
    _ = _ := by field_simp

theorem squareLimit : Tendsto squareCap atTop (𝓝 (1/√2)) := by
  have hh := (tendsto_logb_atTop two).const_mul_atTop (by positivity : (0:ℝ) < √2)
  unfold squareCap lg
  simpa only [one_div, add_zero, Pi.inv_apply] using hh.inv_tendsto_atTop.const_add (1/√2)

/-- A uniform positive gap is what gives one exponential constant for a sequence. -/
theorem uniformGap {X Z K : T} {n m : ℕ} {D w γ c : ℝ}
    (hn : 0 < n) (hD : 0 < D) (test : F.Test Z D (m*w) γ)
    (hg : 0 ≤ γ) (protocol : F.restrict (X^n*K) (Z*K))
    (hc : 0 < c) (gap : 2*D*c ≤ (m:ℝ)/n * w - avg F X) :
    0 < c ∧ γ ≤ (2:ℝ)^(-c*n) := by
  refine ⟨hc, (strongConverse F hn hD test hg protocol).trans ?_⟩
  apply Real.rpow_le_rpow_of_exponent_le two.le
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left gap (Nat.cast_nonneg (α := ℝ) n)]

theorem squareRate (X : T) (K Z : ℕ → T) (m : ℕ → ℕ) (γ : ℕ → ℝ)
    {d : ℝ} (hd : 1 < d) (hX : ∀ ω, F.H ω X ≤ 2 * lg d + 2)
    (protocol : ∀ n, 0 < n → F.restrict (X^n*K n) (Z n*K n))
    (tests : ∀ n, 0 < n → F.Test (Z n) 2 (m n*(2*√2*lg d)) (γ n))
    (hg : ∀ n, 0 < n → 0 < γ n)
    (subexp : Tendsto (fun n => penalty (γ n) / n) atTop (𝓝 0)) :
    limsup (fun n => (m n:ℝ)/n) atTop ≤ squareCap d := by
  have hp : 0 < lg d := logb_pos two hd
  have h := rateCeiling F X K Z m γ (by positivity : 0 < 2*√2*lg d) hX protocol tests hg subexp
  exact (h.1.trans h.2).trans (square hd le_rfl)

#print axioms two
#print axioms avgMono
#print axioms avgAdd
#print axioms avgUpper
#print axioms avgOne
#print axioms avgPow
#print axioms avgProd
#print axioms cancel
#print axioms monogamy
#print axioms budget
#print axioms strongConverse
#print axioms exponentNegative
#print axioms rateCeiling
#print axioms square
#print axioms squareLimit
#print axioms uniformGap
#print axioms squareRate
end Catalysis
