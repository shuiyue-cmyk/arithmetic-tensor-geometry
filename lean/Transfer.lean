module
public import Certificates

/-! The number-theoretic exclusions are parameters. The data below isolate
the quantifiers on assignments, places, precision, and sheets. -/
@[expose] public section
noncomputable section
open Certificates Real Filter
open scoped Topology
namespace Transfer

abbrev Family (I : ℕ → Type) := (j : ℕ) → ℝ → (I j → ℂ) → Prop

/-- Sums of products with finite labels, subject to one shared set of size
bounds. Both CP and network entries have this form. -/
def Presented {I : Type} (cap : Limits) (P : (I → ℂ) → ℝ) (u : ℝ) (T : I → ℂ) : Prop :=
  ∃ (A V σ : Type) (_ : Fintype A) (_ : Fintype V) (_ : Fintype σ)
    (p : I → A → V → σ) (z : σ → ℂ),
    contract p z = T ∧ Fintype.card V ≤ cap.degree ∧
    lg (1+(Fintype.card A:ℝ)) ≤ cap.bits ∧ (∀ j, lg (max 1 ‖z j‖) ≤ cap.logSize) ∧
    ∀ y, P (contract p y) ≤ u

theorem toCert {I : Type} {cap : Limits} {P : (I → ℂ) → ℝ} {u T}
    (h : Presented cap P u T) : Cert cap P u T := by
  obtain ⟨A,V,σ,_,_,_,p,z,rfl,hd,hm,hz,hs⟩ := h
  exact certify p z hd hm hz hs

variable {I : ℕ → Type}

/-- Place indices and approximation predicates are supplied by the arithmetic
problem. The chosen conjugates, special embedding and height data stay fixed. -/
structure Arch (I : ℕ → Type) where
  place : ℕ → Type
  conjugate : ∀ j, place j → I j → ℂ
  selected : ∀ j, Set (place j)
  close : ∀ j, place j → (I j → ℂ) → ℝ → Prop
  valid : ℕ → Prop
  w : ℕ → ℝ
  g : ℕ → ℝ
  H : ℕ → ℝ
  ρ : ℕ → ℝ
  Q : ℕ → ℝ

def Compress (a : Arch I) (F : Family I) (j : ℕ) : Prop :=
  a.valid j ∧ (∀ v, F j (a.w j + 1) (a.conjugate j v)) ∧
    ∀ v ∈ a.selected j, ∃ T, a.close j v T (a.Q j) ∧ F j (a.w j - a.g j) T

theorem archMap (a : Arch I) {F G : Family I} {j : ℕ}
    (h : ∀ u T, F j u T → G j u T) (data : Compress a F j) : Compress a G j := by
  refine ⟨data.1,fun v => h _ _ (data.2.1 v),?_⟩
  intro v hv
  obtain ⟨T,e,t⟩ := data.2.2 v hv
  exact ⟨T,e,h _ _ t⟩

variable (cap : ℕ → Limits) (P : ∀ j, (I j → ℂ) → ℝ)

theorem archimedean (a : Arch I)
    (atg164 : ¬ ∃ᶠ j in atTop, Compress a (fun k => Cert (cap k) (P k)) j ∧
      a.H j / (a.g j)^4 ≤ a.ρ j * a.Q j)
    (data : ∀ᶠ j in atTop, Compress a (fun k => Presented (cap k) (P k)) j)
    (pos : ∀ᶠ j in atTop, 0 < a.g j) :
    ∀ᶠ j in atTop, a.ρ j * a.Q j * (a.g j)^4 < a.H j := by
  rw [not_frequently] at atg164
  filter_upwards [atg164,data,pos] with j h d g
  have c : Compress a (fun k => Cert (cap k) (P k)) j :=
    archMap a (fun _ _ h => toCert h) d
  exact (lt_div_iff₀ (by positivity : 0 < a.g j ^ 4)).mp
    (lt_of_not_ge (fun he => h ⟨c,he⟩))

/-- A half-measure set is chosen after the precision exponent C, length j,
place and embedding. All sheets over that same set must work. -/
structure PrimeData (I : ℕ → Type) where
  test : ℕ → Type
  base : ∀ j, test j → Type
  sheet : ∀ j (v : test j), base j v → Type
  large : ∀ j (v : test j), Set (base j v) → Prop
  close : ∀ j (v : test j) (x : base j v), sheet j v x → (I j → ℂ) → ℝ → Prop
  Q : ℕ → ℝ
  bound : ℕ → ℝ
  valid : ℕ → Prop

def EveryPrecision (a : PrimeData I) (F : Family I) : Prop :=
  (∀ᶠ j in atTop, a.valid j) ∧ ∀ C₀ : ℕ, ∃ C : ℕ, C₀ ≤ C ∧ ∀ᶠ j in atTop,
    ∀ v : a.test j, ∃ S, a.large j v S ∧ ∀ x ∈ S, ∀ y : a.sheet j v x,
      ∃ T, a.close j v x y T (a.Q j * (j:ℝ)^C) ∧ F j (a.bound j) T

theorem finitePrime (a : PrimeData I)
    (atg167 : ¬ EveryPrecision a (fun j => Cert (cap j) (P j))) :
    ¬ EveryPrecision a (fun j => Presented (cap j) (P j)) := by
  rintro ⟨valid,h⟩
  apply atg167
  refine ⟨valid,?_⟩
  intro C₀
  obtain ⟨C,hc,ev⟩ := h C₀
  refine ⟨C,hc,?_⟩
  filter_upwards [ev] with j hj
  intro v
  obtain ⟨S,hs,h⟩ := hj v
  refine ⟨S,hs,?_⟩
  intro x hx y
  obtain ⟨T,near,ok⟩ := h x hx y
  exact ⟨T,near,toCert ok⟩

def gap (s : ℝ) := (s^52)⁻¹

theorem power208 {s : ℝ} (H : ℝ) : H / gap s ^ 4 = H * s^208 := by
  rw [gap,inv_pow,div_inv_eq_mul,← pow_mul]

theorem circuitTransfer (a : Arch I) (s : ℕ → ℝ) (V : Family I)
    (atg164 : ¬ ∃ᶠ j in atTop, Compress a (fun k => Cert (cap k) (P k)) j ∧
      a.H j / (a.g j)^4 ≤ a.ρ j * a.Q j)
    (lemma171 : ∀ᶠ j in atTop, ∀ u T, V j u T → Cert (cap j) (P j) u T)
    (data : ∀ᶠ j in atTop, Compress a V j)
    (scale : ∀ᶠ j in atTop, a.g j = gap (s j)) :
    ∀ᶠ j in atTop, a.ρ j * a.Q j < a.H j * s j ^ 208 := by
  rw [not_frequently] at atg164
  filter_upwards [atg164,lemma171,data,scale] with j hn h d e
  apply lt_of_not_ge
  intro bad
  exact hn ⟨archMap a h d,by rw [e,power208]; exact bad⟩

theorem superposition {m t : ℕ} {s γ w D Z : ℝ}
    (hm : 0 < m) (hg : 0 < γ) (h1 : γ ≤ 1) (width : D ≤ 3)
    (factor : Fin m → Fin t → ℝ) (term : Fin m → ℝ)
    (each : ∀ i j, factor i j ≤ w-gap s)
    (productRule : ∀ i, term i ≤ ∑ j, factor i j)
    (sumRule : ∀ u, (∀ i, term i ≤ u) → Z ≤ u + D*lg m)
    (atg83 : t*w ≤ Z + D*lg ((γ^2)⁻¹)) :
    (2:ℝ)^((t:ℝ)*gap s/3) * γ^2 ≤ m := by
  have hcost (i : Fin m) : term i ≤ t*(w-gap s) := by
    refine (productRule i).trans ?_
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using Finset.sum_le_sum (s := Finset.univ) (fun j _ => each i j)
  have b := sumRule _ hcost
  have hn : 0 ≤ lg m := logb_nonneg two (by exact_mod_cast hm)
  have hc : 0 ≤ lg ((γ^2)⁻¹) := logb_nonneg two (by
    rw [← one_div, le_div_iff₀ (by positivity)]
    nlinarith)
  rw [← Real.logb_le_logb two (by positivity) (by positivity),
    logb_mul (by positivity) (by positivity),logb_rpow (by norm_num) (by norm_num)]
  have he := mul_le_mul_of_nonneg_right width (add_nonneg hn hc)
  unfold lg at *
  rw [logb_inv] at atg83 he
  linarith

theorem amplify {s γ : ℝ} {m t : ℕ} (hs : 0 < s) (ht : s^53 ≤ (t:ℝ))
    (h : (2:ℝ)^((t:ℝ)*gap s/3)*γ^2 ≤ m) : (2:ℝ)^(s/3)*γ^2 ≤ m := by
  have he : s ≤ (t:ℝ)*gap s := by
    rw [gap, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    convert ht using 1
    ring
  exact le_trans (mul_le_mul_of_nonneg_right
    (rpow_le_rpow_of_exponent_le two.le (by linarith)) (sq_nonneg γ)) h

#print axioms toCert
#print axioms archMap
#print axioms archimedean
#print axioms finitePrime
#print axioms power208
#print axioms circuitTransfer
#print axioms superposition
#print axioms amplify
end Transfer
