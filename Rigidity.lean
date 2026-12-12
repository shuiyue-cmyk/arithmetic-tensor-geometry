module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.GCongr

public section
noncomputable section
open Real Finset
namespace Rigidity
abbrev lg := logb 2
lemma two : (1:ℝ) < 2 := by norm_num

/-- ATG sum rule for a superposition. An upper envelope handles vanishing summands. -/
structure SumData (r : ℕ) (D P : ℝ) where
  pos : 0 < r
  width : 0 < D
  I : Type
  value : I → ℝ
  sup : IsLUB (Set.range value) P
  score : I → Fin r → ℝ
  sumRule : ∀ i, ∀ W : ℝ, (∀ j, score i j ≤ W) → value i ≤ W + D * lg r

variable {r : ℕ} {D P W w γ a b h : ℝ}
def Bounded (s : SumData r D P) (W : ℝ) := ∀ i j, s.score i j ≤ W

theorem sumBound (s : SumData r D P) (hw : Bounded s W) :
    P ≤ W + D * lg r := by
  apply s.sup.2
  rintro _ ⟨i, rfl⟩
  exact s.sumRule i W (hw i)

/-- ATG A.1 gives a common cut value for all functionals, code by code. -/
theorem codeBound (s : SumData r D P) (cut : Fin r → ℝ)
    (restriction : ∀ i j, s.score i j ≤ cut j) (hu : ∀ j, cut j ≤ W) : Bounded s W :=
  fun i j => (restriction i j).trans (hu j)

theorem correlation (s : SumData r D P) (hw : Bounded s W) (hg : 0 < γ)
    (atg83 : w ≤ P + D * lg ((γ^2)⁻¹)) :
    γ^2 * (2:ℝ)^((w-W)/D) ≤ r := by
  have rp := s.pos
  rw [← Real.logb_le_logb two (by positivity) (by positivity),
      logb_mul (by positivity) (by positivity), logb_rpow (by norm_num) (by norm_num),
      add_comm, ← le_sub_iff_add_le, div_le_iff₀ s.width]
  unfold lg at *
  rw [logb_inv] at atg83
  linarith [sumBound s hw]

theorem modTwo (s : SumData r D P) (hw : Bounded s W) (atg81 : w ≤ P) :
    (2:ℝ)^((w-W)/D) ≤ r := by
  have rp := s.pos
  rw [← le_logb_iff_rpow_le two (by positivity), div_le_iff₀ s.width]
  change (w-W) ≤ lg r * D
  linarith [sumBound s hw]

def entropy (a b : ℝ) : ℝ := -((1-a-b)*lg (1-a-b) + a*lg a + b*lg b)

/-- The two separate excess terms of ATG 8.1. -/
structure Errors (w P D a b χ : ℝ) where
  ha : 0 ≤ a
  hb : 0 ≤ b
  ht : 0 < 1-a-b
  L : ℝ
  G : ℝ
  hL : L ≤ χ
  hG : G ≤ χ
  atg81 : (1-a-b)*(w-P) ≤ a*L + b*G + D*entropy a b

theorem twoErrors (s : SumData r D P) (hw : Bounded s W) (e : Errors w P D a b 0) :
    (2:ℝ)^((w-W)/D - entropy a b / (1-a-b)) ≤ r := by
  have rp := s.pos
  rw [← le_logb_iff_rpow_le two (by positivity), sub_le_iff_le_add, div_le_iff₀ s.width]
  have h1 : w-P ≤ entropy a b / (1-a-b) * D := by
    rw [div_mul_eq_mul_div, le_div_iff₀ e.ht]
    linarith [e.atg81, mul_nonpos_of_nonneg_of_nonpos e.ha e.hL,
      mul_nonpos_of_nonneg_of_nonpos e.hb e.hG]
  linarith [sumBound s hw]

lemma gapPower {d : ℝ} (hd : 0 < d) (x : ℝ) :
    (2:ℝ)^(x * lg d) = d^x := by
  rw [mul_comm, Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
    Real.rpow_logb (by norm_num) (by norm_num) hd]

theorem cross {d : ℝ} (hd : 0 < d) (k : ℕ) (s : SumData r D P)
    (hw : Bounded s (√2*k*lg d)) (hg : 0 < γ)
    (ht : 2*k*lg d ≤ P + D * lg ((γ^2)⁻¹)) :
    γ^2 * d^((2-√2)*k/D) ≤ r := by
  rw [← gapPower hd, show (2-√2)*k/D * lg d =
    (2*k*lg d - √2*k*lg d)/D by ring]
  exact correlation s hw hg ht

theorem square {d : ℝ} (hd : 0 < d) (s : SumData r 2 P)
    (hw : Bounded s (2*lg d)) :
    (∀ γ : ℝ, 0 < γ → 2*√2*lg d ≤ P + 2 * lg ((γ^2)⁻¹) →
      γ^2 * d^(√2-1) ≤ r) ∧
    (2*√2*lg d ≤ P → d^(√2-1) ≤ r) := by
  rw [← gapPower hd, show (√2-1)*lg d = (2*√2*lg d-2*lg d)/2 by ring]
  exact ⟨fun _ hg ht => correlation s hw hg ht, modTwo s hw⟩

section Fourier
open ZMod AddChar
variable {q : ℕ} [NeZero q] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Coordinate orthogonality, valid also for composite cyclic alphabets. -/
lemma orthogonal (u : ZMod q) :
    ∑ x : ZMod q, stdAddChar (u*x) = if u = 0 then (q:ℂ) else 0 := by
  split_ifs with hu
  · simp [hu, ZMod.card]
  · exact sum_eq_zero_of_ne_one (isPrimitive_stdAddChar q hu)

/-- Choose the last symbol to be minus the sum of the free symbols.
The unnormalized transform has precisely the repetition support. -/
theorem parityFourier (f : ι → ZMod q) (z : ZMod q) :
    (∑ x : ι → ZMod q, stdAddChar ((∑ j, f j * x j) + z * (-(∑ j, x j)))) =
    if ∀ j, f j = z then (q:ℂ)^Fintype.card ι else 0 := by
  classical
  have conv (x : ι → ZMod q) :
      stdAddChar ((∑ j, f j * x j) + z * (-(∑ j, x j))) =
      ∏ j, stdAddChar ((f j-z)*x j) := by
    rw [mul_neg, ← sub_eq_add_neg, Finset.mul_sum, ← Finset.sum_sub_distrib]
    simp only [← sub_mul]
    generalize (univ : Finset ι) = t
    induction t using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih => rw [sum_insert hi, prod_insert hi, map_add_eq_mul, ih]
  simp_rw [conv]
  rw [← Fintype.prod_sum (fun j (x : ZMod q) => stdAddChar ((f j-z)*x))]
  simp_rw [orthogonal, sub_eq_zero]
  split_ifs with h
  · simp [h]
  · push Not at h
    obtain ⟨j,hj⟩ := h
    exact Finset.prod_eq_zero (mem_univ j) (by simp [hj])
end Fourier

/-- Transferring the two tests along a rescaled local unitary.
The scale applies to both tensors, hence twice to the inner product. -/
theorem transfer {x y l c inner : ℝ} (hx : 0 < x) (hy : 0 < y) (hc : 0 < c)
    (normTest corrTest : ℝ → ℝ → Prop) {P' : ℝ} (invariant : P' = P)
    (n : normTest P' (c*l/(c*y))) (g : corrTest P' (c^2*inner/(c*x*(c*y)))) :
    normTest P (l/y) ∧ corrTest P (inner/(x*y)) := by
  rw [invariant, show c*l/(c*y) = l/y by field_simp] at n
  rw [invariant, show c^2*inner/(c*x*(c*y)) = inner/(x*y) by field_simp] at g
  exact ⟨n,g⟩

/-- The three-mode Hölder bound, via concavity with equal weights. -/
theorem holder (x : Fin 3 → ℝ) (hx : ∀ i, 0 ≤ x i) :
    ∑ i, (x i)^(2/3:ℝ) ≤ 3 * ((∑ i, x i)/3)^(2/3:ℝ) := by
  have hh := (Real.concaveOn_rpow (by norm_num : (0:ℝ) ≤ 2/3) (by norm_num)).le_map_sum
    (t := univ) (w := fun _ : Fin 3 => (1/3:ℝ)) (p := x)
    (by intros; norm_num) (by norm_num) (fun i _ => hx i)
  simp only [smul_eq_mul, ← Finset.mul_sum] at hh
  rw [show (∑ i, x i)/3 = 1/3 * ∑ i, x i by ring]
  linarith

/-- d times each slice count is the capacity of the corresponding pair of wires.
The exponential form avoids taking logs of zero slice counts. -/
theorem sliceUpper {d R : ℝ} (hd : 0 < d) (hR : 0 < R)
    (counts : Fin 3 → ℝ) (hc : ∀ i, 0 ≤ counts i) (hs : ∑ i, counts i = R)
    (degeneration : (2:ℝ)^(2/3*P) ≤ ∑ i, (d*counts i)^(2/3:ℝ)) :
    P ≤ lg d + lg R + 1/2 * lg 3 := by
  have h := holder (fun i => d*counts i) (fun i => mul_nonneg hd.le (hc i))
  rw [← Finset.mul_sum, hs] at h
  have hlog := logb_le_logb_of_le two (by positivity) (degeneration.trans h)
  rw [logb_rpow (by norm_num) (by norm_num), logb_mul (by norm_num) (by positivity),
      logb_rpow_eq_mul_logb_of_pos (by positivity), logb_div (by positivity) (by norm_num),
      logb_mul hd.ne' hR.ne'] at hlog
  unfold lg
  linarith

theorem borderSlice {d R : ℝ} (hd : 0 < d) (hR : 0 < R)
    (counts : Fin 3 → ℝ) (hc : ∀ i, 0 ≤ counts i) (hs : ∑ i, counts i = R)
    (degeneration : (2:ℝ)^(2/3*P) ≤ ∑ i, (d*counts i)^(2/3:ℝ))
    (e : Errors (3/2 * lg d) P (3/2) a b (2 * lg d - 3/2 * lg d)) :
    1/2 * lg d - 1/2 * lg 3 -
      (1/2 * (a+b) * lg d + 3/2 * entropy a b)/(1-a-b) ≤ lg R := by
  have hu := sliceUpper hd hR counts hc hs degeneration
  rw [sub_le_comm, le_div_iff₀ e.ht]
  linarith [mul_le_mul_of_nonneg_left hu e.ht.le, e.atg81,
    mul_le_mul_of_nonneg_left e.hL e.ha, mul_le_mul_of_nonneg_left e.hG e.hb]

/-- Disjoint local alphabet slots can be grouped back into the same physical mode. -/
theorem productSupport {J : Type} [Fintype J] (A c : J → ℂ) (diag : J → Prop)
    [DecidablePred diag] [Decidable (∀ i, diag i)]
    (localFactor : ∀ i, A i = if diag i then c i else 0) :
    ∏ i, A i = if ∀ i, diag i then ∏ i, c i else 0 := by
  split_ifs with h
  · exact prod_congr rfl fun i _ => by simp [localFactor, h i]
  · push Not at h
    obtain ⟨i, hi⟩ := h
    exact prod_eq_zero (mem_univ i) (by simp [localFactor, hi])

def normTest (D w PL : ℝ) (P ε : ℝ) : Prop :=
  let x := lg (1+3*ε)
  0 < 1-x → (1-x)*(w-P) ≤ x * max 0 (PL-w) + D * entropy x 0

/-- The norm test uses the spectral value of the error tensor, separately from Z. -/
theorem duality {x y l c inner PL P' PL' : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hc : 0 < c)
    (invZ : P' = P) (invL : PL' = PL)
    (n : normTest D w PL' P' (c*l/(c*y)))
    (g : w ≤ P' + D * lg (((c^2*inner/(c*x*(c*y)))^2)⁻¹)) :
    normTest D w PL P (l/y) ∧ w ≤ P + D * lg (((inner/(x*y))^2)⁻¹) := by
  subst PL'
  exact transfer hx hy hc (normTest D w PL)
    (fun p t => w ≤ p + D * lg ((t^2)⁻¹)) invZ n g

abbrev Cube (d : ℕ) := Fin d × Fin d × Fin d → ℂ
def diagonal (d : ℕ) : Cube d := fun (i,j,k) => if i=j ∧ j=k then 1 else 0
def frob {d : ℕ} (X : Cube d) : ℝ := √(∑ i, ‖X i‖ ^ 2)
def alpha {d : ℕ} (L : Cube d) := lg (1+3*(frob L / √(d:ℝ)))
def beta (B Q : ℕ) := (B:ℝ) / (B+Q:ℝ)

structure Perturbation {d : ℕ} (B Q : ℕ) (Z L G : Cube d) : Prop where
  qpos : 0 < Q
  split : diagonal d = Z + L + G
  dyadic : ∀ i, ∃ z : ℤ, (2:ℂ)^B * Z i = z
  divisible : ∀ i, ∃ z : ℤ, G i = (2:ℂ)^Q * z
  valid : 0 < 1-alpha L-beta B Q

/-- Data needed to instantiate the scalar theorem at a concrete tensor. -/
structure SliceGeometry {d : ℕ} (Z : Cube d) (rank : Cube d → ℕ) (P : ℝ) where
  positive : 0 < rank Z
  counts : Fin 3 → ℝ
  nonneg : ∀ i, 0 ≤ counts i
  total : ∑ i, counts i = rank Z
  wires : (2:ℝ)^(2/3*P) ≤ ∑ i, ((d:ℝ)*counts i)^(2/3:ℝ)

theorem perturbed {d B Q : ℕ} (hd : 0 < d) (Z L G : Cube d) (rank : Cube d → ℕ)
    (data : Perturbation B Q Z L G) (geo : SliceGeometry Z rank P)
    (atg : Perturbation B Q Z L G → Errors (3/2*lg d) P (3/2)
      (alpha L) (beta B Q) (2*lg d-3/2*lg d)) :
    1/2*lg d - 1/2*lg 3 -
      (1/2*(alpha L+beta B Q)*lg d + 3/2*entropy (alpha L) (beta B Q)) /
      (1-alpha L-beta B Q) ≤ lg (rank Z) :=
  borderSlice (by exact_mod_cast hd) (by exact_mod_cast geo.positive)
    geo.counts geo.nonneg geo.total geo.wires (atg data)

#print axioms productSupport
#print axioms duality
#print axioms perturbed
#print axioms two
#print axioms sumBound
#print axioms codeBound
#print axioms correlation
#print axioms modTwo
#print axioms twoErrors
#print axioms gapPower
#print axioms cross
#print axioms square
#print axioms orthogonal
#print axioms parityFourier
#print axioms transfer
#print axioms holder
#print axioms sliceUpper
#print axioms borderSlice
end Rigidity
