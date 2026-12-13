module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Linarith

/-! Noncommutative coefficient windows. Identical subexpressions are shared.
    A word is padded outside its active positions. Only ordered splits are used. -/
@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Central

inductive Gate (X R : Type) where
  | leaf (c : R) (linear : X → R)
  | scale (c : R) (u : Gate X R)
  | plus (u v : Gate X R)
  | times (u v : Gate X R)

variable {X R : Type} [CommSemiring R]
abbrev Word (X : Type) := ℕ → X
def nodes : Gate X R → Finset (Gate X R)
  | .leaf _ _ => ∅
  | .scale _ u => nodes u
  | .plus u v => insert (.plus u v) (nodes u ∪ nodes v)
  | .times u v => insert (.times u v) (nodes u ∪ nodes v)

def coef : Gate X R → ℕ → ℕ → Word X → R
  | .leaf c l, a, k, x => if k = 0 then c else if k = 1 then l (x a) else 0
  | .scale c u, a, k, x => c * coef u a k x
  | .plus u v, a, k, x => coef u a k x + coef v a k x
  | .times u v, a, k, x => ∑ j ∈ range (k+1), coef u a j x * coef v (a+j) (k-j) x

def Outside (a k : ℕ) (f : Word X → R) : Prop :=
  ∀ x y, (∀ j, j < a ∨ a+k ≤ j → x j = y j) → f x = f y

theorem locality (u : Gate X R) (a k : ℕ) (x y : Word X)
    (h : ∀ i, a ≤ i → i < a+k → x i = y i) :
    coef u a k x = coef u a k y := by
  induction u generalizing a k with
  | leaf c l =>
    by_cases e : k = 1
    · simp [coef,e,h a le_rfl (by omega)]
    · simp [coef,e]
  | scale c u ih => rw [coef, coef, ih a k h]
  | plus u v hu hv => rw [coef, coef, hu a k h, hv a k h]
  | times u v hu hv =>
    rw [coef, coef]
    refine sum_congr rfl fun j hj => ?_
    have := mem_range.mp hj
    rw [hu a j (fun i hi hj => h i hi (by omega)),
        hv (a+j) (k-j) (fun i hi hj => h i (by omega) (by omega))]

def band (d k : ℕ) := d < 3*k ∧ 3*k ≤ 2*d
abbrev Pair (X R : Type) := Gate X R × ℕ
abbrev Slot (X R : Type) := Pair X R × ℕ
def slots (d : ℕ) (U : Finset (Pair X R)) :=
  (U ×ˢ range d).filter fun t => band d t.1.2 ∧ t.2+t.1.2 ≤ d

def basis (t : Slot X R) := coef t.1.1 t.2 t.1.2

def Rep (S : Finset (Slot X R)) (f : Word X → R) : Prop :=
  ∃ B : Slot X R → Word X → R, (∀ t, Outside t.2 t.1.2 (B t)) ∧
    ∀ x, f x = ∑ t ∈ S, basis t x * B t x

theorem zeroRep (S : Finset (Slot X R)) : Rep S (fun _ => 0) :=
  ⟨fun _ _ => 0, fun _ _ _ _ => rfl, by simp⟩

theorem sumRep {S : Finset (Slot X R)} (n : ℕ) (f : ℕ → Word X → R)
    (h : ∀ j ∈ range n, Rep S (f j)) : Rep S (fun x => ∑ j ∈ range n, f j x) := by
  induction n with
  | zero => simpa using zeroRep S
  | succ n ih =>
    obtain ⟨B,hb,eb⟩ := ih fun j hj => h j (mem_range.mpr (by have := mem_range.mp hj; omega))
    obtain ⟨C,hc,ec⟩ := h n (mem_range.mpr (by omega))
    refine ⟨fun t x => B t x + C t x, fun t x y e => by dsimp; rw [hb t x y e,hc t x y e], ?_⟩
    intro x
    dsimp at eb ⊢
    rw [sum_range_succ, eb x, ec x]
    simp only [mul_add, sum_add_distrib]

def Covers (d : ℕ) (U : Finset (Pair X R)) (u : Gate X R) : Prop :=
  ∀ v ∈ nodes u, ∀ k, band d k → (∃ a x, coef v a k x ≠ 0) → (v,k) ∈ U

theorem terminal {d a k : ℕ} {U : Finset (Pair X R)} {u : Gate X R}
    (self : u ∈ nodes u) (cov : Covers d U u) (hk : band d k) (ha : a+k ≤ d)
    {H : Word X → R} (hh : Outside a k H) :
    Rep (slots d U) (fun x => H x * coef u a k x) := by
  by_cases act : ∃ a x, coef u a k x ≠ 0
  · have hm : ((u,k),a) ∈ slots d U := mem_filter.mpr ⟨mem_product.mpr
      ⟨cov u self k hk act,mem_range.mpr (by have := hk.1; omega)⟩,hk,ha⟩
    refine ⟨fun t x => if t = ((u,k),a) then H x else 0, ?_, ?_⟩
    · intro t x y h
      dsimp
      split_ifs with ht
      · subst t; exact hh x y h
      · rfl
    · intro x
      simp [mul_ite,hm,basis,mul_comm]
  · push Not at act
    simp only [act,mul_zero]
    exact zeroRep _

/-- The continuation carries all previously peeled siblings. It is independent
of the active window, including when a previously visited gate is shared. -/
theorem walk {d : ℕ} (hd : 3 ≤ d) (U : Finset (Pair X R)) (u : Gate X R)
    (cov : Covers d U u) (a k : ℕ) (ha : a+k ≤ d) (hk : d < 3*k)
    (H : Word X → R) (hh : Outside a k H) :
    Rep (slots d U) (fun x => H x * coef u a k x) := by
  induction u generalizing a k H with
  | leaf c l =>
    have h0 : k ≠ 0 := by omega
    have h1 : k ≠ 1 := by omega
    simpa [coef,h0,h1] using zeroRep (slots d U)
  | scale c u ih =>
    have h := ih (by simpa only [Covers,nodes] using cov) a k ha hk
      (fun x => H x*c) (fun x y e => by dsimp; rw [hh x y e])
    simpa only [coef,mul_assoc] using h
  | plus u v hu hv =>
    by_cases b : 3*k ≤ 2*d
    · exact terminal (by simp [nodes]) cov ⟨hk,b⟩ ha hh
    obtain ⟨B,hb,eb⟩ := hu (fun g hg => cov g (by simp [nodes,hg])) a k ha hk H hh
    obtain ⟨C,hc,ec⟩ := hv (fun g hg => cov g (by simp [nodes,hg])) a k ha hk H hh
    refine ⟨fun t x => B t x + C t x, fun t x y e => by dsimp; rw [hb t x y e,hc t x y e], ?_⟩
    intro x
    dsimp at eb ec ⊢
    rw [coef,mul_add,eb x,ec x]
    simp only [mul_add,sum_add_distrib]
  | times u v hu hv =>
    by_cases b : 3*k ≤ 2*d
    · exact terminal (by simp [nodes]) cov ⟨hk,b⟩ ha hh
    simp only [coef, Finset.mul_sum]
    apply sumRep (f := fun j x => H x * (coef u a j x * coef v (a+j) (k-j) x))
    intro j hj
    have := mem_range.mp hj
    by_cases e : d < 3*j
    · have h := hu (fun g hg => cov g (by simp [nodes,hg])) a j (by omega) e
        (fun x => H x * coef v (a+j) (k-j) x) (by
          intro x y h
          dsimp
          rw [hh x y (fun i hi => h i (by omega)), locality v (a+j) (k-j) x y
            (fun i hi _ => h i (Or.inr hi))])
      simpa only [mul_assoc, mul_comm (coef v _ _ _) (coef u _ _ _)] using h
    · have h := hv (fun g hg => cov g (by simp [nodes,hg])) (a+j) (k-j) (by omega)
        (by omega) (fun x => H x * coef u a j x) (by
          intro x y h
          dsimp
          rw [hh x y (fun i hi => h i (by omega)), locality u a j x y
            (fun i _ hi => h i (Or.inl hi))])
      simpa only [mul_assoc] using h

theorem decomposition {d : ℕ} (hd : 3 ≤ d) (u : Gate X R)
    {U : Finset (Pair X R)} (cov : Covers d U u) :
    Rep (slots d U) (coef u 0 d) ∧ (slots d U).card ≤ U.card*d := by
  refine ⟨?_, (card_filter_le _ _).trans (by rw [card_product,card_range])⟩
  simpa using walk hd U u cov 0 d (by omega) (by omega) (fun _ => 1) (fun _ _ _ => rfl)

theorem allDegrees {d : ℕ} (u : Gate X R) :
    Covers d (nodes u ×ˢ range (d+1)) u := by
  intro v hv k hk _
  exact mem_product.mpr ⟨hv,mem_range.mpr (by have := hk.2; omega)⟩

theorem homogeneous {d : ℕ} (u : Gate X R) (deg : Gate X R → ℕ)
    (h : ∀ v ∈ nodes u, ∀ a k x, coef v a k x ≠ 0 → k = deg v) :
    Covers d ((nodes u).image (fun v => (v,deg v))) u := by
  rintro v hv k _ ⟨a,x,e⟩
  rw [h v hv a k x e]
  exact mem_image_of_mem _ hv

variable {K : Type} [CommSemiring K]
def relabel (f : R → K) : Gate X R → Gate X K
  | .leaf c l => .leaf (f c) (f ∘ l)
  | .scale c u => .scale (f c) (relabel f u)
  | .plus u v => .plus (relabel f u) (relabel f v)
  | .times u v => .times (relabel f u) (relabel f v)

omit [CommSemiring R] [CommSemiring K] in
theorem sharing (f : R → K) (u : Gate X R) :
    nodes (relabel f u) = (nodes u).image (relabel f) := by
  induction u <;> simp_all [nodes, relabel, image_union]

theorem mapCoef (f : R → K) (g : K →+* R) (hg : ∀ c, g (f c) = c)
    (u : Gate X R) (a k : ℕ) (x : Word X) :
    g (coef (relabel f u) a k x) = coef u a k x := by
  induction u generalizing a k with
  | leaf c l => simp [relabel,coef,apply_ite g,hg]
  | scale c u ih => simp [relabel,coef,hg,ih]
  | plus u v hu hv => simp [relabel,coef,hu,hv]
  | times u v hu hv => simp [relabel,coef,map_sum,hu,hv]

theorem binaryLift (u : Gate X (ZMod 2)) :
    ∃ v : Gate X ℤ, (nodes v).card ≤ (nodes u).card ∧
      ∀ a k x, ((coef v a k x : ℤ) : ZMod 2) = coef u a k x := by
  let f := fun c : ZMod 2 => (c.val : ℤ)
  refine ⟨relabel f u, by rw [sharing]; exact card_image_le, ?_⟩
  exact mapCoef f (Int.castRingHom (ZMod 2)) (by intro c; simp [f]) u

/-- Position-dependent coordinate sampling after decomposition. The ambient
alphabet can be arbitrary, including all N² variables of a matrix circuit. -/
theorem restrictRep {Y : Type} {f : Word X → R} {S : Finset (Slot X R)}
    (rep : Rep S f) (pick : ℕ → Y → X) :
    ∃ A B : Slot X R → Word Y → R,
      (∀ t x y, (∀ i, t.2 ≤ i → i < t.2+t.1.2 → x i = y i) → A t x = A t y) ∧
      (∀ t, Outside t.2 t.1.2 (B t)) ∧
      ∀ x, f (fun i => pick i (x i)) = ∑ t ∈ S, A t x * B t x := by
  obtain ⟨B,hb,e⟩ := rep
  let p (x : Word Y) : Word X := fun i => pick i (x i)
  refine ⟨fun t x => basis t (p x), fun t x => B t (p x), ?_, ?_, fun x => e (p x)⟩
  · intro t x y h
    exact locality _ _ _ _ _ (fun i hi he => congrArg (pick i) (h i hi he))
  · intro t x y h
    exact hb t _ _ (fun i hi => congrArg (pick i) (h i hi))

theorem generalSize (u : Gate X R) (d : ℕ) :
    ∃ U, Covers d U u ∧ U.card ≤ (nodes u).card * (d+1) :=
  ⟨_, allDegrees u, by rw [card_product, card_range]⟩

theorem homogeneousSize (u : Gate X R) (d : ℕ) (deg : Gate X R → ℕ)
    (h : ∀ v ∈ nodes u, ∀ a k x, coef v a k x ≠ 0 → k = deg v) :
    ∃ U, Covers d U u ∧ U.card ≤ (nodes u).card :=
  ⟨_, homogeneous u deg h, card_image_le⟩

#print axioms locality
#print axioms zeroRep
#print axioms sumRep
#print axioms terminal
#print axioms walk
#print axioms decomposition
#print axioms allDegrees
#print axioms homogeneous
#print axioms sharing
#print axioms mapCoef
#print axioms binaryLift
#print axioms restrictRep
#print axioms generalSize
#print axioms homogeneousSize
end Central
