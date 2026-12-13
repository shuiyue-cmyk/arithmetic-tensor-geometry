module
public import Robust

@[expose] public section
noncomputable section
open Central Robust Arc Real Finset
open scoped Classical
namespace Blocks
variable {m n s : ℕ}

abbrev Rows (m : ℕ) := Fin m × Bool
def column (x : Rows m → Bool) (i : Rows m) : Rows m :=
  (i.1, x i ^^ i.2)

theorem permutationTest (x : Rows m → Bool) :
    Function.Bijective (column x) ↔ ∀ j, x (j,false) = x (j,true) := by
  constructor
  · intro h j
    by_contra ne
    have hc : column x (j,false) = column x (j,true) := by
      simp only [column]
      cases he : x (j,false) <;> cases hf : x (j,true) <;> simp_all
    have := h.1 hc
    simp at this
  · intro h
    have invol : Function.Involutive (column x) := by
      rintro ⟨j,b⟩
      have e (a : Bool) : x (j,a) = x (j,true) := by cases a; exact h j; rfl
      simp only [column,e]
      cases b <;> cases x (j,true) <;> rfl
    exact invol.bijective

def select (i : Rows m) (b : Bool) : Rows m × Rows m := (i,(i.1,b ^^ i.2))

theorem selectInjective (i : Rows m) : Function.Injective (select i) := by
  intro x y h
  obtain ⟨j,b⟩ := i
  cases x <;> cases y <;> cases b <;> simp_all [select]

theorem wordInjective {ι A B : Type} (p : ι → A → B) (h : ∀ i, Function.Injective (p i)) :
    Function.Injective (fun x : ι → A => fun i => p i (x i)) := by
  intro x y e
  exact funext fun i => h i (congrFun e i)

theorem projection {I J : Type} [Fintype I] [Fintype J] (p : I → J)
    (h : Function.Injective p) (cost : J → ℝ) (hc : ∀ j, 0 ≤ cost j) :
    ∑ i, cost (p i) ≤ ∑ j, cost j := by
  rw [← Finset.sum_image (f := cost) h.injOn]
  exact Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => hc j)

theorem blockProjection (cost : (Rows m → Rows m × Rows m) → ℝ)
    (hc : ∀ j, 0 ≤ cost j) :
    ∑ x : Rows m → Bool, cost (fun i => select i (x i)) ≤ ∑ j, cost j :=
  projection _ (wordInjective select selectInjective) cost hc

variable {I : Type} [Fintype I]
def mistakes (T : I → ℤ) (X : I → ZMod 2) : ℕ :=
  (univ.filter fun i => (T i : ZMod 2) ≠ X i).card

def mass (L : I → ℤ) : ℝ := ∑ i, (L i : ℝ)^2

theorem residual (T Z : I → ℤ) (X : I → ZMod 2) (e : ∀ i, (Z i : ZMod 2) = X i) :
    ∃ L G : I → ℤ, T = Z+L+G ∧ (∀ i, 2 ∣ G i) ∧ mass L = mistakes T X := by
  let L (i : I) : ℤ := if (T i : ZMod 2) ≠ X i then 1 else 0
  refine ⟨L,fun i => T i - Z i - L i, ?_, ?_, ?_⟩
  · funext i
    simp only [Pi.add_apply]; ring
  · intro i
    change (2:ℤ) ∣ T i - Z i - L i
    rw [← show ((2:ℕ):ℤ) = 2 by norm_num, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    rw [Int.cast_sub,Int.cast_sub,e i]
    by_cases he : (T i : ZMod 2) = X i
    · simp [L,he]
    · have all : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
      have h1 := (all ((T i : ZMod 2) - X i)).resolve_left (sub_ne_zero.mpr he)
      rw [h1]; simp [L,he]
  · unfold mass mistakes
    calc
      _ = ∑ _i ∈ univ.filter (fun i => (T i : ZMod 2) ≠ X i), (1:ℝ) := by
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl fun i _ => by unfold L; split <;> norm_num
      _ = _ := by simp

def alpha (c : ℝ) := lg (1+3*√c)

theorem admissible {u c : ℝ} (hu : 0 ≤ u) (hc : u ≤ c) (ht : c < 1/9) :
    0 ≤ alpha u ∧ alpha u ≤ alpha c ∧ alpha c < 1 := by
  have sq := sq_sqrt (hu.trans hc)
  have h : √c < 1/3 := by nlinarith
  refine ⟨logb_nonneg two (by have := sqrt_nonneg u; linarith), ?_, ?_⟩
  · exact logb_le_logb_of_le two (by positivity) (by gcongr)
  · exact (logb_lt_logb two (by positivity : 0 < 1+3*√c)
      (by linarith : 1+3*√c < 2)).trans_eq (logb_self_eq_one two)

variable {Y X : Type} [Inhabited Y] [Fintype Y]

/-- Zero-excess specialization of ATG 8.1 at an integer target.
The binary argument supplies both errors, rather than assuming a Hamming law. -/
def IntegerTest (sp : Spectrum m n Y ℤ) (T : Tensor (2*m) Y ℤ) : Prop :=
  ∀ Z L G, T = Z+L+G → (∀ i, (2:ℤ) ∣ G i) →
    let a := alpha (mass L / (n:ℝ)^m)
    a < 1 → (1-a-0)*(target n m - sp.P Z) ≤ π * H a 0

theorem hamming (hm : 2 ≤ m) (hn : 2 ≤ n) (hs : 0 < s)
    (sp : Spectrum m n Y ℤ) (T : Tensor (2*m) Y ℤ) (atg : IntegerTest sp T)
    (u : Gate X (ZMod 2)) (p : ℕ → Y → X) (cost : (nodes u).card ≤ s)
    {c : ℝ} (hc : c < 1/9)
    (h : (mistakes T (sample (2*m) u p) : ℝ) ≤ c * (n:ℝ)^m) :
    growth n m * (2:ℝ)^(-loss (alpha c) 0) / ((2*m*(2*m+1):ℕ):ℝ) ≤ s := by
  obtain ⟨v,hv,ev⟩ := binaryLift u
  obtain ⟨L,G,e,eg,el⟩ := residual T (sample (2*m) v p) (sample (2*m) u p)
    (fun i => ev _ _ _)
  have h1 : mass L / (n:ℝ)^m ≤ c := (div_le_iff₀ (by positivity)).mpr (el ▸ h)
  obtain ⟨ha,hb,ht⟩ := admissible (by rw [el]; positivity) h1 hc
  exact generalErrors hm hn hs sp v p (hv.trans cost) ha le_rfl hb (by linarith)
    (atg _ _ _ e eg (hb.trans_lt ht))

theorem additive {R : Type} [CommSemiring R] (hm : 2 ≤ m) (hs : 0 < s)
    (sp : Spectrum m 2 Bool R) (u : Gate X R) (p : ℕ → Bool → X)
    (cost : (nodes u).card ≤ s) {x y z ε : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (err : x^2+y^2-2*z ≤ (ε*y)^2)
    (atg83 : target 2 m ≤ sp.P (sample (2*m) u p) + π * lg (((z/(x*y))^2)⁻¹)) :
    (1-ε^2)*growth 2 m / ((2*m*(2*m+1):ℕ):ℝ) ≤ s := by
  refine le_trans ?_ (generalCorrelation hm le_rfl hs sp u p cost (by positivity) atg83)
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (noiseCosine hx hy err)
    (by unfold growth; positivity)) (by positivity)

#print axioms permutationTest
#print axioms selectInjective
#print axioms wordInjective
#print axioms projection
#print axioms blockProjection
#print axioms residual
#print axioms admissible
#print axioms hamming
#print axioms additive
end Blocks
