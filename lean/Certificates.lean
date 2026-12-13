module
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.GCongr

/-! Explicit integer polynomial certificates for CP expansions and
network contractions. Labels are summed, site variables are multiplied.
The same variable may occur more than once. -/
@[expose] public section
noncomputable section
open MvPolynomial Real Finset
open scoped Classical
namespace Certificates

abbrev lg := Real.logb 2
lemma two : (1:ℝ) < 2 := by norm_num
variable {A V I σ : Type} [Fintype A] [Fintype V]

def entry (p : A → V → σ) : MvPolynomial σ ℤ :=
  ∑ a, ∏ v, X (p a v)

def mass (f : MvPolynomial σ ℤ) := ∑ d ∈ f.support, |f.coeff d|

theorem degree (p : A → V → σ) : (entry p).totalDegree ≤ Fintype.card V := by
  apply totalDegree_finsetSum_le
  intro a _
  refine (totalDegree_finsetProd _ _).trans ?_
  simp

theorem positiveCoeff (p : A → V → σ) (d : σ →₀ ℕ) :
    0 ≤ (entry p).coeff d := by
  let f : MvPolynomial σ ℕ := ∑ a, ∏ v, X (p a v)
  have e : entry p = MvPolynomial.map (Nat.castRingHom ℤ) f := by
    simp [entry, f]
  rw [e,coeff_map]
  simp

theorem coefficientMass (p : A → V → σ) : mass (entry p) = Fintype.card A := by
  calc
    _ = eval (fun _ => (1:ℤ)) (entry p) := by
      rw [eval_eq,mass]
      exact sum_congr rfl fun d _ => by simp [abs_of_nonneg (positiveCoeff p d)]
    _ = _ := by simp [entry]

def contract (p : I → A → V → σ) (z : σ → ℂ) (i : I) := ∑ a, ∏ v, z (p i a v)
def run (φ : I → MvPolynomial σ ℤ) (z : σ → ℂ) (i : I) :=
  eval₂Hom (Int.castRingHom ℂ) z (φ i)

theorem evaluate (p : I → A → V → σ) (z : σ → ℂ) :
    run (fun i => entry (p i)) z = contract p z := by
  funext i
  simp [run,entry,contract]

structure Limits where
  degree : ℕ
  bits : ℝ
  logSize : ℝ

/-- Uniform spectral bound for every assignment. Parameter heights are
bounded only at the specified assignment, as in ATG Definition 16.1. -/
def Cert (cap : Limits) (P : (I → ℂ) → ℝ) (u : ℝ) (T : I → ℂ) : Prop :=
  ∃ (σ : Type) (_ : Fintype σ) (φ : I → MvPolynomial σ ℤ) (z : σ → ℂ),
    run φ z = T ∧
    (∀ i, (φ i).totalDegree ≤ cap.degree) ∧
    (∀ i, lg (1+(mass (φ i):ℝ)) ≤ cap.bits) ∧
    (∀ j, lg (max 1 ‖z j‖) ≤ cap.logSize) ∧
    ∀ y : σ → ℂ, P (run φ y) ≤ u

variable {cap : Limits} {P : (I → ℂ) → ℝ} {u : ℝ}

theorem certify [Fintype σ] (p : I → A → V → σ) (z : σ → ℂ)
    (hd : Fintype.card V ≤ cap.degree) (hm : lg (1+(Fintype.card A:ℝ)) ≤ cap.bits)
    (hz : ∀ j, lg (max 1 ‖z j‖) ≤ cap.logSize)
    (hs : ∀ y, P (contract p y) ≤ u) :
    Cert cap P u (contract p z) := by
  refine ⟨σ,inferInstance,fun i => entry (p i),z,evaluate p z,?_,?_,hz,?_⟩
  · exact fun i => (degree _).trans hd
  · intro i
    rw [coefficientMass,Int.cast_natCast]
    exact hm
  · intro y
    rw [evaluate]
    exact hs y

/-- CP rank uses one label and one parameter per site, label and local index. -/
def cpPick (R : ℕ) (i : V → I) (j : Fin R) (v : V) := (j,v,i v)

theorem cp [Fintype I] (R : ℕ) (_hR : 0 < R) (z : Fin R × V × I → ℂ)
    (hd : Fintype.card V ≤ cap.degree) (hm : lg (1+(R:ℝ)) ≤ cap.bits)
    (hz : ∀ j, lg (max 1 ‖z j‖) ≤ cap.logSize)
    (score : ((V → I) → ℂ) → ℝ) (D : ℝ) (hu : D*lg R ≤ u)
    (sumRule : ∀ q : Fin R → V → I → ℂ,
      score (fun i => ∑ j, ∏ v, q j v (i v)) ≤ D*lg R) :
    Cert cap score u (fun i => ∑ j, ∏ v, z (j,v,i v)) := by
  refine certify (cpPick R) z hd (by simpa using hm) hz ?_
  intro y
  exact (sumRule (fun j v i => y (j,v,i))).trans hu

variable {E : Type} [Fintype E]

theorem labelBits (d : E → ℕ) (hd : ∀ e, 0 < d e) :
    lg (1+(Fintype.card (∀ e, Fin (d e)) : ℝ)) ≤ 1 + ∑ e, lg (d e) := by
  have h (e : E) : (1:ℝ) ≤ d e := by exact_mod_cast hd e
  have h1 : 1 ≤ ∏ e, (d e:ℝ) := by
    generalize (Finset.univ : Finset E) = s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi]
      exact one_le_mul_of_one_le_of_one_le (h i) ih
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin,Nat.cast_prod]
  refine (logb_le_logb_of_le two (by linarith : (0:ℝ) < 1+∏ e, (d e:ℝ))
    (show 1+∏ e, (d e:ℝ) ≤ 2 * ∏ e, (d e:ℝ) by linarith)).trans ?_
  rw [logb_mul (by norm_num) (by linarith),logb_self_eq_one two,logb_prod]
  intro e _
  linarith [h e]

/-- For a graph tensor, p selects a site's variable from its incident
bond labels and physical index. The spectral restriction bound is external. -/
theorem network [Fintype σ] (d : E → ℕ) (hd : ∀ e, 0 < d e)
    (p : I → (∀ e, Fin (d e)) → V → σ) (z : σ → ℂ)
    (hc : Fintype.card V ≤ cap.degree) (hm : 1 + ∑ e, lg (d e) ≤ cap.bits)
    (hz : ∀ j, lg (max 1 ‖z j‖) ≤ cap.logSize)
    (length : E → ℝ) (hu : ∑ e, length e * lg (d e) ≤ u)
    (wire : ∀ y, P (contract p y) ≤ ∑ e, length e * lg (d e)) :
    Cert cap P u (contract p z) :=
  certify p z hc ((labelBits d hd).trans hm) hz (fun y => (wire y).trans hu)

#print axioms two
#print axioms degree
#print axioms positiveCoeff
#print axioms coefficientMass
#print axioms evaluate
#print axioms certify
#print axioms cp
#print axioms labelBits
#print axioms network
end Certificates
