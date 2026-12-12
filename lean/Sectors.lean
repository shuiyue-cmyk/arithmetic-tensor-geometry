module

public import Mathlib.Analysis.Subadditive
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import all Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.GCongr

public section
noncomputable section
open Real Filter Set Finset
open scoped Topology
namespace Sectors
abbrev lg := logb 2

section Duality
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A point at length n means a normalized degree and *lower bound* on its
normalized log-value. This is what makes the concatenation law valid. -/
structure Samples (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  atLength : ℕ → Set (E × ℝ)
  repeatBlock : ∀ {n k x}, 0 < n → 0 < k → x ∈ atLength n → x ∈ atLength (k*n)
  join : ∀ {n m x y}, 0 < n → 0 < m → x ∈ atLength n → y ∈ atLength m →
    ((n:ℝ)/(n+m:ℝ)) • x + ((m:ℝ)/(n+m:ℝ)) • y ∈ atLength (n+m)
  F : (E →L[ℝ] ℝ) → ℝ
  scored : ∀ t, IsLUB {v | ∃ n > 0, ∃ x ∈ atLength n, x.2 + t x.1 = v} (F t)

variable (A : Samples E)
def raw : Set (E × ℝ) := {x | ∃ n > 0, x ∈ A.atLength n}
def region := closure (raw A)
def dom := Prod.fst '' region A
def g (p : E) := sSup {v | (p,v) ∈ region A}

theorem tail (N : ℕ) :
    region A = closure {x | ∃ n > N, x ∈ A.atLength n} := by
  unfold region
  congr 1
  ext x
  constructor
  · rintro ⟨n,hn,hx⟩
    exact ⟨(N+1)*n, by nlinarith, A.repeatBlock hn (Nat.succ_pos N) hx⟩
  · rintro ⟨n,hn,hx⟩
    exact ⟨n, by omega, hx⟩

theorem rationalMix {x y : E × ℝ} (hx : x ∈ raw A) (hy : y ∈ raw A)
    (q : ℚ) (h0 : (0:ℝ) < q) (h1 : (q:ℝ) < 1) :
    (q:ℝ) • x + (1-(q:ℝ)) • y ∈ raw A := by
  obtain ⟨n,hn,hx⟩ := hx
  obtain ⟨m,hm,hy⟩ := hy
  have hd : (0:ℝ) < q.den := by exact_mod_cast q.den_pos
  rw [Rat.cast_def, lt_div_iff₀ hd] at h0
  rw [Rat.cast_def, div_lt_iff₀ hd] at h1
  simp only [zero_mul, one_mul] at h0 h1
  let a := q.num.toNat
  let b := q.den - a
  have ha : 0 < q.num := by exact_mod_cast h0
  have ea : (a:ℝ) = q.num := by
    unfold a
    exact_mod_cast Int.toNat_of_nonneg ha.le
  have pa : 0 < a := by unfold a; omega
  have al : a < q.den := by rw [← ea] at h1; exact_mod_cast h1
  have pb : 0 < b := Nat.sub_pos_of_lt al
  have eb : (b:ℝ) = q.den - (a:ℝ) := Nat.cast_sub al.le
  have h := A.join (by positivity : 0 < a*m*n) (by positivity : 0 < b*n*m)
    (A.repeatBlock hn (by positivity) hx) (A.repeatBlock hm (by positivity) hy)
  refine ⟨a*m*n+b*n*m, by positivity, ?_⟩
  push_cast at h
  have e : (a:ℝ)*m*n+b*n*m = (q.den:ℝ)*m*n := by rw [eb]; ring
  rw [e] at h
  rw [Rat.cast_def, ← ea]
  rw [show (a:ℝ)*m*n/(q.den*m*n:ℝ) = a/(q.den:ℝ) by field_simp,
      show (b:ℝ)*n*m/(q.den*m*n:ℝ) = 1-a/(q.den:ℝ) by rw [eb]; field_simp] at h
  exact h

theorem convexRegion : Convex ℝ (region A) := by
  intro x hx y hy a b ha hb hab
  have hc : IsClosed (region A) := isClosed_closure
  have realMix {u v : E × ℝ} (hu : u ∈ raw A) (hv : v ∈ raw A) :
      a • u + b • v ∈ region A := by
    let f (t : ℝ) := max 0 (min 1 t)
    have hf : Continuous f := by unfold f; fun_prop
    have main : f a • u + (1-f a) • v ∈ region A := by
      refine Rat.denseRange_cast.induction_on
        (p := fun t : ℝ => f t • u + (1-f t) • v ∈ region A) a
        (hc.preimage (by fun_prop : Continuous (fun t => f t • u + (1-f t) • v))) ?_
      intro q
      rcases le_or_gt (q:ℝ) 0 with h|h
      · have e : f q = 0 := max_eq_left (min_le_of_right_le h)
        simpa [e] using (show v ∈ region A from subset_closure hv)
      rcases le_or_gt 1 (q:ℝ) with k|k
      · have e : f q = 1 := by simp [f, min_eq_left k]
        simpa [e] using (show u ∈ region A from subset_closure hu)
      · rw [show f q = q by simp [f, min_eq_right k.le, max_eq_right h.le]]
        exact subset_closure (rationalMix A hu hv q h k)
    rw [show f a = a by simp [f, min_eq_right (show a ≤ 1 by linarith), max_eq_right ha],
      show 1-a = b by linarith] at main
    exact main
  refine closure_minimal (t := {u | a • u + b • y ∈ region A}) ?_
    (hc.preimage (by fun_prop : Continuous (fun u => a • u + b • y))) hx
  intro u hu
  exact closure_minimal (t := {v | a • u + b • v ∈ region A})
    (fun _ hv => realMix hu hv) (hc.preimage (by fun_prop : Continuous
      (fun v => a • u + b • v))) hy

theorem upper (t : E →L[ℝ] ℝ) {x : E × ℝ} (hx : x ∈ region A) :
    x.2 + t x.1 ≤ A.F t := by
  refine closure_minimal (t := {z : E × ℝ | z.2 + t z.1 ≤ A.F t}) ?_
    (isClosed_le (by fun_prop) continuous_const) hx
  rintro z ⟨n, hn, hz⟩
  exact (A.scored t).1 ⟨n,hn,z,hz,rfl⟩

theorem fiber {p : E} (hp : p ∈ dom A) :
    (p,g A p) ∈ region A ∧ ∀ z, (p,z) ∈ region A → z ≤ g A p := by
  obtain ⟨⟨p,v⟩, hv, rfl⟩ := hp
  have hb : BddAbove {z | (p,z) ∈ region A} := by
    refine ⟨A.F 0, fun z hz => ?_⟩
    simpa using upper A 0 (x := (p,z)) hz
  have hc : IsClosed {z | (p,z) ∈ region A} :=
    isClosed_closure.preimage (continuous_const.prodMk continuous_id)
  exact ⟨hc.csSup_mem ⟨v,hv⟩ hb, fun _ hz => le_csSup hb hz⟩

theorem concavity : ConcaveOn ℝ (dom A) (g A) := by
  have cv : Convex ℝ (dom A) := (convexRegion A).linear_image (LinearMap.fst ℝ E ℝ)
  refine ⟨cv, ?_⟩
  intro x hx y hy a b ha hb h
  exact (fiber A (cv hx hy ha hb h)).2 _
    (convexRegion A (fiber A hx).1 (fiber A hy).1 ha hb h)

theorem affineBound {p : E} (hp : p ∈ dom A) (t : E →L[ℝ] ℝ) :
    g A p ≤ A.F t - t p := le_sub_iff_add_le.mpr (by
      have h := upper A t (fiber A hp).1
      dsimp at h
      linarith)

/-- Separate a point vertically above the limiting hypograph.
Comparing the separator at the same degree forces positive vertical slope. -/
theorem separate {p : E} (hp : p ∈ dom A) {z : ℝ} (hz : g A p < z) :
    ∃ t, A.F t - t p < z := by
  have hn : (p,z) ∉ region A := fun h => (not_le_of_gt hz) ((fiber A hp).2 z h)
  obtain ⟨f,u,hu,hu'⟩ :=
    geometric_hahn_banach_closed_point (convexRegion A) isClosed_closure hn
  let c := f (0,1)
  have split (x : E) (y : ℝ) : f (x,y) = f (x,0) + y*c := by
    rw [show (x,y) = (x,0) + y • ((0,1) : E × ℝ) by ext <;> simp, map_add, map_smul]
    rfl
  have h0 := hu _ (fiber A hp).1
  rw [split] at hu' h0
  have hc : 0 < c := by nlinarith
  let t := c⁻¹ • (f.comp (ContinuousLinearMap.inl ℝ E ℝ))
  have ht (x : E) : t x = f (x,0) / c := by
    change c⁻¹ * f (x,0) = _
    rw [div_eq_mul_inv, mul_comm]
  have hs : A.F t ≤ u/c := by
    apply (A.scored t).2
    rintro _ ⟨n,hn,⟨x,y⟩,hxy,rfl⟩
    have h := hu (x,y) (subset_closure (show (x,y) ∈ raw A from ⟨n,hn,hxy⟩))
    rw [split] at h
    simp only [ht]
    rw [← le_sub_iff_add_le, ← sub_div, le_div_iff₀ hc]
    linarith
  refine ⟨t, lt_of_le_of_lt (sub_le_sub hs (le_refl (t p))) ?_⟩
  rw [ht, ← sub_div, div_lt_iff₀ hc]
  linarith

theorem fenchel {p : E} (hp : p ∈ dom A) :
    g A p = sInf (Set.range fun t => A.F t - t p) := by
  symm
  apply IsGLB.csInf_eq _ (Set.range_nonempty _)
  constructor
  · rintro _ ⟨t,rfl⟩
    exact affineBound A hp t
  · intro z hz
    by_contra! bad
    obtain ⟨t,ht⟩ := separate A hp bad
    exact ht.not_ge (hz (Set.mem_range_self t))

theorem usc : UpperSemicontinuousOn (g A) (dom A) := by
  intro p hp z hz
  obtain ⟨t,ht⟩ := separate A hp hz
  have h : Continuous (fun x => A.F t - t x) := by fun_prop
  filter_upwards [mem_nhdsWithin_of_mem_nhds
    (h.continuousAt (x := p) (gt_mem_nhds ht)), self_mem_nhdsWithin] with x hx hd
  exact (affineBound A hd t).trans_lt hx

end Duality


section Orbit
variable {s r : ℕ} {G : Type} [Group G] [Fintype G] [MulAction G (Fin s)]
abbrev Degree (s : ℕ) := Fin s → ℕ
def turn (u : G) (k : Degree s) : Degree s := fun i => k (u • i)
def coords (k : Degree s) : Fin s → ℝ := fun i => k i
def balanced (s r m : ℕ) : Degree s := fun _ => r*m
def poly {s} (bases : Set (Degree s)) := convexHull ℝ (coords '' bases)

structure Action (G : Type) [Group G] [Fintype G] (s t : ℕ) [MulAction G (Fin s)] : Prop where
  trans : ∀ i j : Fin s, ∃ u : G, u • i = j
  size : Fintype.card G = s*t
  spos : 0 < s

variable {t : ℕ} (act : Action G s t)
include act

theorem orbitCount (k : Degree s) (R : ℕ) (total : ∑ i, k i = R) :
    (∑ u : G, turn u k) = fun _ => R*t := by
  funext i
  let f (j : Fin s) := ∑ u : G, k (u • j)
  have he (j : Fin s) : f j = f i := by
    obtain ⟨a,rfl⟩ := act.trans i j
    exact Fintype.sum_equiv (Equiv.mulRight a) _ _ fun u => by
      simp [mul_smul]
  have h : s * f i = s * (R*t) := calc
    _ = ∑ j : Fin s, f i := by simp
    _ = ∑ j : Fin s, f j := Finset.sum_congr rfl fun j _ => (he j).symm
    _ = ∑ u : G, ∑ j : Fin s, k (u • j) := by unfold f; rw [Finset.sum_comm]
    _ = ∑ _u : G, R := by
      refine Finset.sum_congr rfl fun u _ => ?_
      exact (Fintype.sum_equiv (MulAction.toPerm u) _ k (fun _ => rfl)).trans total
    _ = _ := by simp [act.size]; ring
  rw [Finset.sum_apply]
  exact Nat.eq_of_mul_eq_mul_left act.spos h

theorem barycenter (bases : Set (Degree s)) (k : Degree s)
    (hk : ∑ i, k i = r) (perm : ∀ u : G, turn u k ∈ bases) :
    (fun _ : Fin s => (r:ℝ)/s) ∈ poly bases := by
  have hg : (0:ℝ) < Fintype.card G := by positivity
  have hs := act.spos
  have ht : 0 < t := by
    have h : 0 < s*t := act.size ▸ Fintype.card_pos
    exact Nat.pos_of_mul_pos_left h
  have hc := (convex_convexHull ℝ (coords '' bases)).sum_mem
    (t := Finset.univ) (w := fun _ : G => (Fintype.card G : ℝ)⁻¹)
    (z := fun u => coords (turn u k)) (fun _ _ => by positivity)
    (by simp [hg.ne']) (fun u _ => subset_convexHull ℝ _ ⟨_,perm u,rfl⟩)
  have he : (∑ u : G, (Fintype.card G : ℝ)⁻¹ • coords (turn u k)) =
      fun _ : Fin s => (r:ℝ)/s := by
    funext i
    have h := congrFun (orbitCount act k r hk) i
    simp only [Finset.sum_apply] at h
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, coords, ← Finset.mul_sum,
      ← Nat.cast_sum, h, act.size, Nat.cast_mul]
    field_simp
  rw [he] at hc
  exact hc

/-- Integer decomposition on a base polytope and the determinant support criterion
are separate inputs. Neither requires symmetry of the spectral functional. -/
theorem nonvanishing (bases : Set (Degree s)) (k : Degree s)
    (hk : ∑ i, k i = r) (perm : ∀ u : G, turn u k ∈ bases)
    (NZ : ℕ → Degree s → Prop)
    (idp : ∀ N : ℕ, 0 < N → ∀ v : Degree s, ((N:ℝ)⁻¹ • coords v) ∈ poly bases →
      ∃ b : Fin N → Degree s, (∀ i, b i ∈ bases) ∧ ∑ i, b i = v)
    (support : ∀ N (b : Fin N → Degree s), (∀ i, b i ∈ bases) → NZ N (∑ i, b i))
    (m : ℕ) (hm : 0 < m) : NZ (s*m) (balanced s r m) := by
  have hs := act.spos
  have e : ((s*m:ℕ):ℝ)⁻¹ • coords (balanced s r m) = fun _ : Fin s => (r:ℝ)/s := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, coords, balanced, Nat.cast_mul]
    field_simp
  obtain ⟨b,hb,hv⟩ := idp (s*m) (by positivity) (balanced s r m)
    (by rw [e]; exact barycenter act bases k hk perm)
  rw [← hv]
  exact support _ b hb
end Orbit

/-- Logs already normalized by Δ ln 2, so the score is in bits of the
spectral point. Length zero is the scalar unit. -/
structure Model (s r : ℕ) (W : ℝ) where
  NZ : ℕ → Degree s → Prop
  P : ℕ → Degree s → ℝ
  logRank : ℕ → Degree s → ℝ
  unit : NZ 0 0
  scalar : P 0 0 = 0
  join : ∀ n m k l, NZ n k → NZ m l →
    NZ (n+m) (k+l) ∧ P n k + P m l ≤ P (n+m) (k+l)
  bound : ∀ n k, NZ n k → P n k ≤ n*W
  rank : ∀ n k, NZ n k → P n k ≤ logRank n k
  atgB : ∀ n : ℕ, 0 < n → ∃ k, NZ n k ∧ (∑ i, k i) = r*n ∧
    n*W - s*lg (n+1:ℝ) ≤ P n k

variable {s r t : ℕ} {W : ℝ} (M : Model s r W)
def seqVal (m : ℕ) := M.P (s*m) (balanced s r m)
def seqRank (m : ℕ) := M.logRank (s*m) (balanced s r m)

theorem blocks {ι : Type} (n : ℕ) (k : ι → Degree s) (h : ∀ i, M.NZ n (k i))
    (U : Finset ι) :
    M.NZ (U.card*n) (∑ i ∈ U, k i) ∧
    ∑ i ∈ U, M.P n (k i) ≤ M.P (U.card*n) (∑ i ∈ U, k i) := by
  classical
  induction U using Finset.induction_on with
  | empty => simp [M.unit, M.scalar]
  | @insert i U hi ih =>
    rw [Finset.card_insert_of_notMem hi, Nat.succ_mul, Nat.add_comm,
      Finset.sum_insert hi, Finset.sum_insert hi]
    have hh := M.join _ _ _ _ (h i) ih.1
    exact ⟨hh.1, (add_le_add le_rfl ih.2).trans hh.2⟩

variable {G : Type} [Group G] [Fintype G] [MulAction G (Fin s)]
def Symmetry (G : Type) [Group G] [MulAction G (Fin s)] :=
  ∀ n k, M.NZ n k → ∀ u : G, M.NZ n (turn u k) ∧ M.P n (turn u k) = M.P n k

theorem orbitBound (act : Action G s t) (sym : Symmetry M G)
    (n : ℕ) (hn : 0 < n) :
    (s:ℝ)*(t*n:ℝ)*W - (s*t:ℝ)*s*lg (n+1:ℝ) ≤ seqVal M (t*n) ∧
    seqVal M (t*n) ≤ seqRank M (t*n) := by
  obtain ⟨k,hk,hc,hp⟩ := M.atgB n hn
  have h := blocks M n (fun u : G => turn u k) (fun u => (sym n k hk u).1) univ
  have e : (∑ u : G, turn u k) = balanced s r (t*n) := by
    rw [orbitCount act k _ hc]
    funext i
    unfold balanced
    ring
  simp only [e, Finset.card_univ, act.size, Nat.mul_assoc, (fun u => (sym n k hk u).2),
    Finset.sum_const, nsmul_eq_mul, Nat.cast_mul] at h
  refine ⟨le_trans ?_ h.2, M.rank _ _ h.1⟩
  nlinarith [mul_le_mul_of_nonneg_left hp (by positivity : (0:ℝ) ≤ s*t)]


lemma logSmall :
    Tendsto (fun n : ℕ => lg (n+1:ℝ) / (n:ℝ)) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_logb_div_mul_add_atTop (b := 2) 1 (-1) 1 (by norm_num)).comp
    (tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop)
  simpa [Function.comp_def, lg] using h

def AllBalanced := ∀ m, 0 < m → M.NZ (s*m) (balanced s r m)

theorem valid (all : AllBalanced M) (m : ℕ) :
    M.NZ (s*m) (balanced s r m) := by
  rcases Nat.eq_zero_or_pos m with h|h
  · subst m
    rw [Nat.mul_zero, show balanced s r 0 = 0 by funext i; simp [balanced]]
    exact M.unit
  exact all m h

theorem super (all : AllBalanced M) :
    Subadditive (fun m => -seqVal M m) := by
  intro m n
  have eq : balanced s r m + balanced s r n = balanced s r (m+n) := by
    funext i
    simp [balanced, mul_add]
  have h := (M.join _ _ _ _ (valid M all m) (valid M all n)).2
  rw [eq, ← Nat.mul_add] at h
  unfold seqVal
  linarith

theorem widthLimit (act : Action G s t) (sym : Symmetry M G) (all : AllBalanced M) :
    Tendsto (fun m : ℕ => seqVal M m / ((s:ℝ)*m)) atTop (𝓝 W) := by
  have hs := act.spos
  have ht : 0 < t := by
    have e : 0 < s*t := act.size ▸ Fintype.card_pos
    exact Nat.pos_of_mul_pos_left e
  have upper' (m : ℕ) (hm : 0 < m) : seqVal M m / m ≤ (s:ℝ)*W := by
    have u := M.bound _ _ (valid M all m)
    push_cast at u
    rw [div_le_iff₀ (by positivity)]
    unfold seqVal
    linarith
  have hb : BddBelow (Set.range fun m : ℕ => -seqVal M m / (m:ℝ)) := by
    refine ⟨min 0 (-((s:ℝ)*W)), ?_⟩
    rintro _ ⟨m,rfl⟩
    rcases Nat.eq_zero_or_pos m with h|h
    · simp [h]
    · simp only [neg_div]
      exact (min_le_right _ _).trans (neg_le_neg (upper' m h))
  have lim := ((super M all).tendsto_lim hb).neg
  simp only [neg_div, neg_neg] at lim
  have subseq : Tendsto (fun n => t*n) atTop atTop := by
    refine tendsto_atTop_mono (f := fun n => n) (fun n => ?_) tendsto_id
    exact Nat.le_mul_of_pos_left n ht
  have hlow : Tendsto (fun n : ℕ => (s:ℝ)*W - (s:ℝ)^2 * (lg (n+1:ℝ)/n))
      atTop (𝓝 ((s:ℝ)*W)) := by
    simpa using (logSmall.const_mul ((s:ℝ)^2)).const_sub ((s:ℝ)*W)
  have hsqueeze : Tendsto (fun n : ℕ => seqVal M (t*n) / ((t*n:ℕ):ℝ))
      atTop (𝓝 ((s:ℝ)*W)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have h := (orbitBound M act sym n hn).1
      rw [le_div_iff₀ (by positivity)]
      refine le_trans (le_of_eq ?_) h
      push_cast
      field_simp
    · filter_upwards [eventually_gt_atTop 0] with n hn
      exact upper' _ (by positivity)
  have he := tendsto_nhds_unique (lim.comp subseq) hsqueeze
  rw [he] at lim
  have l := lim.div_const (s:ℝ)
  rw [mul_div_cancel_left₀ _ (by positivity : (s:ℝ) ≠ 0)] at l
  exact l.congr (fun n => by ring)

lemma two : (1:ℝ) < 2 := by norm_num

theorem gaussianRatio {F Δ B D c : ℝ} (hc : 0 < c) (hd : 0 < D)
    (hF : F = c*log 2*B) (hD : Δ = c*D) : F / (Δ*log 2) = B/D := by
  have hl := log_pos two
  rw [hF,hD]
  field_simp

theorem wedge (U : Model s 1 1) (act : Action G s 1) (sym : Symmetry U G)
    (n : ℕ) (hn : 0 < n) :
    (2:ℝ)^(s*n) / (n+1:ℝ)^(s^2) ≤ (2:ℝ)^seqRank U n := by
  have h := orbitBound U act sym n hn
  have h' := h.1.trans h.2
  simp only [Nat.cast_one, mul_one, one_mul] at h'
  rw [← Real.logb_le_iff_le_rpow two (by positivity), Real.logb_div (by positivity) (by positivity),
    Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one two]
  push_cast
  unfold lg at h'
  nlinarith



theorem gaussianLimit {F Δ B D c : ℝ} (hc : 0 < c) (hd : 0 < D)
    (hF : F = c*log 2*B) (hD : Δ = c*D)
    (U : Model s r (F / (Δ*log 2)))
    (act : Action G s t) (sym : Symmetry U G) (all : AllBalanced U) :
    Tendsto (fun m : ℕ => seqVal U m / ((s:ℝ)*m)) atTop (𝓝 (B/D)) := by
  exact (gaussianRatio hc hd hF hD) ▸ widthLimit U act sym all

theorem chooseMono {N k l : ℕ} (hkl : k ≤ l) (hl : l ≤ N/2) :
    N.choose k ≤ N.choose l := by
  induction l, hkl using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

theorem chooseEntropy {N k : ℕ} {p : ℝ}
    (hp : 0 < p) (hq : p < 1) (hk : k ≤ N) (he : (k:ℝ) = N*p) :
    lg (N.choose k) ≤ N * (binEntropy p / log 2) := by
  have hq' : 0 < 1-p := by linarith
  have hh : p^k * (1-p)^(N-k) * (N.choose k : ℝ) ≤ 1 := by
    have h := Finset.single_le_sum (s := Finset.range (N+1))
      (f := fun j => p^j * (1-p)^(N-j) * (N.choose j : ℝ))
      (fun i _ => by positivity)
      (Finset.mem_range.mpr (show k < N+1 by omega))
    rw [← add_pow, add_sub_cancel, one_pow] at h
    exact h
  have hc : 0 < (N.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk
  have h := Real.log_le_log (by positivity) hh
  rw [log_one, Real.log_mul (by positivity) hc.ne', Real.log_mul (by positivity)
    (by positivity), log_pow, log_pow, Nat.cast_sub hk, he] at h
  unfold lg logb
  rw [binEntropy, log_inv, log_inv, ← mul_div_assoc, div_le_div_iff_of_pos_right (log_pos two)]
  linarith

/-- Every possible smaller side of an odd bipartition, uniformly in the cut. -/
theorem oddGap (U : Model s 1 1) (act : Action G s 1) (sym : Symmetry U G)
    (hs : 3 ≤ s) (ho : Odd s) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ a : ℕ, a ≤ s/2 →
      (2:ℝ)^(c*n) * ((s*n).choose (a*n) : ℝ) ≤ (2:ℝ)^seqRank U n := by
  have hhalf : 2 * (s/2) < s := by obtain ⟨j,hj⟩ := ho; omega
  have hp0 : 0 < s/2 := by omega
  let p := ((s/2:ℕ):ℝ)/(s:ℝ)
  have hs' : 0 < (s:ℝ) := by positivity
  have hp : 0 < p := by unfold p; positivity
  have hp' : p < 2⁻¹ := by
    rw [show (2:ℝ)⁻¹ = 1/2 by norm_num]
    unfold p
    rw [div_lt_div_iff₀ hs' (by norm_num), one_mul, mul_comm]
    exact_mod_cast hhalf
  let H := binEntropy p / log 2
  have hH : H < 1 := (div_lt_one (log_pos two)).mpr
    (binEntropy_lt_log_two.mpr hp'.ne)
  let c := (s:ℝ)*(1-H)/2
  have hc : 0 < c := by unfold c; have := sub_pos.mpr hH; positivity
  refine ⟨c,hc,?_⟩
  have hlim := logSmall.const_mul ((s:ℝ)^2)
  rw [mul_zero] at hlim
  filter_upwards [hlim.eventually (gt_mem_nhds hc), eventually_gt_atTop 0] with n h hn
  intro a ha
  have e : s/2 * n ≤ s*n/2 := by
    have hh := Nat.mul_le_mul_right n hhalf.le
    rw [Nat.mul_assoc] at hh
    omega
  have hce := chooseEntropy (N := s*n) (k := s/2*n) hp (by linarith)
    (by omega) (by unfold p; push_cast; field_simp)
  have hm := chooseMono (Nat.mul_le_mul_right n ha) e
  have hcn : 0 < ((s*n).choose (a*n) : ℝ) := by
    exact_mod_cast Nat.choose_pos (show a*n ≤ s*n by
      exact Nat.mul_le_mul_right n (by omega))
  have hlog := (Real.logb_le_logb_of_le two hcn (Nat.cast_le.mpr hm)).trans hce
  have hh := orbitBound U act sym n hn
  have hbound := hh.1.trans hh.2
  simp only [Nat.cast_one, mul_one, one_mul] at hbound
  change (s:ℝ)^2 * (lg (n+1:ℝ)/n) < c at h
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity)] at h
  rw [← Real.logb_le_iff_le_rpow two (by positivity), logb_mul (by positivity) hcn.ne',
    logb_rpow (by norm_num) (by norm_num)]
  rw [Nat.cast_mul] at hlog
  change lg _ ≤ (s:ℝ)*n*H at hlog
  change c*n + lg _ ≤ _
  unfold c at *
  nlinarith



/-- Binary labels for the support of exterior multiplication, indexed from zero. -/
def label (u : Finset ℕ) : ℕ := ∑ i ∈ u, 2^i

theorem digitBound {u : Finset ℕ} {n : ℕ} (hu : u ⊆ Finset.range n) :
    label u < 2^n := by
  have h := Finset.sum_le_sum_of_subset (f := fun i => (2:ℕ)^i) hu
  have e := geom_sum_mul_add (1:ℕ) n
  norm_num at e
  unfold label
  omega

theorem recover (n : ℕ) (u v : Finset ℕ) (hu : u ⊆ Finset.range n)
    (hv : v ⊆ Finset.range n) (he : label u = label v) : u = v := by
  induction n generalizing u v with
  | zero =>
    simp at hu hv
    exact hu.trans hv.symm
  | succ n ih =>
    have erase (w : Finset ℕ) (hw : w ⊆ Finset.range (n+1)) :
        w.erase n ⊆ Finset.range n := by
      intro i hi
      obtain ⟨hi',hi⟩ := Finset.mem_erase.mp hi
      have := Finset.mem_range.mp (hw hi)
      exact Finset.mem_range.mpr (by omega)
    have split (w : Finset ℕ) :
        label w = label (w.erase n) + if n ∈ w then 2^n else 0 := by
      by_cases h : n ∈ w
      · simp only [h, ↓reduceIte, label]
        exact (Finset.sum_erase_add _ _ h).symm
      · simp [h]
    have h1 := digitBound (erase u hu)
    have h2 := digitBound (erase v hv)
    have hn : n ∈ u ↔ n ∈ v := by
      have h3 := split u
      have h4 := split v
      split_ifs at h3 h4 <;> first | tauto | omega
    have e : label (u.erase n) = label (v.erase n) := by
      rw [split u, split v] at he
      simp only [hn] at he
      exact Nat.add_right_cancel he
    have h := ih _ _ (erase u hu) (erase v hv) e
    ext i
    by_cases hi : i = n
    · exact hi ▸ hn
    · simpa [hi] using (show i ∈ u.erase n ↔ i ∈ v.erase n by rw [h])

theorem tight {N : ℕ} (u : Fin s → Finset ℕ)
    (pd : (↑(Finset.univ : Finset (Fin s)) : Set (Fin s)).PairwiseDisjoint u)
    (cover : Finset.univ.biUnion u = Finset.range N) :
    (∑ j, label (u j)) + 1 = 2^N := by
  unfold label
  rw [← Finset.sum_biUnion pd, cover]
  simpa using geom_sum_mul_add (1:ℕ) N

theorem distinctSlices {N : ℕ} {u v : Fin s → Finset ℕ}
    (hu : ∀ i, u i ⊆ Finset.range N) (hv : ∀ i, v i ⊆ Finset.range N)
    (su : (∑ j, label (u j)) + 1 = 2^N)
    (sv : (∑ j, label (v j)) + 1 = 2^N)
    (i : Fin s) (same : ∀ j, j ≠ i → u j = v j) : u i = v i := by
  apply recover N _ _ (hu i) (hv i)
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)] at su sv
  have h : ∑ j ∈ Finset.univ.erase i, label (u j) = ∑ j ∈ Finset.univ.erase i, label (v j) :=
    Finset.sum_congr rfl fun j hj => by rw [same j (mem_erase.mp hj).1]
  omega



theorem matroidWidth {F Δ B D c : ℝ} (hc : 0 < c) (hd : 0 < D)
    (hF : F = c*log 2*B) (hD : Δ = c*D)
    (U : Model s r (F / (Δ * log 2)))
    (act : Action G s t) (sym : Symmetry U G)
    (bases : Set (Degree s)) (k : Degree s)
    (hk : ∑ i, k i = r) (perm : ∀ u : G, turn u k ∈ bases)
    (idp : ∀ N : ℕ, 0 < N → ∀ v : Degree s, ((N:ℝ)⁻¹ • coords v) ∈ poly bases →
      ∃ b : Fin N → Degree s, (∀ i, b i ∈ bases) ∧ ∑ i, b i = v)
    (support : ∀ N (b : Fin N → Degree s), (∀ i, b i ∈ bases) → U.NZ N (∑ i, b i)) :
    AllBalanced U ∧ Tendsto (fun m : ℕ => seqVal U m / ((s:ℝ)*m)) atTop (𝓝 (B/D)) ∧
    ∀ n : ℕ, 0 < n →
      (s:ℝ)*(t*n:ℝ)*(B/D) - (s*t:ℝ)*s*lg (n+1:ℝ) ≤ seqRank U (t*n) := by
  have all : AllBalanced U := nonvanishing act bases k hk perm U.NZ idp support
  refine ⟨all, gaussianLimit hc hd hF hD U act sym all, fun n hn => ?_⟩
  have h := orbitBound U act sym n hn
  exact (gaussianRatio hc hd hF hD) ▸ h.1.trans h.2

theorem triple {Γ : Type} [Group Γ] [Fintype Γ] [MulAction Γ (Fin 3)]
    (U : Model 3 1 1) (act : Action Γ 3 1) (sym : Symmetry U Γ)
    (n : ℕ) (hn : 0 < n) :
    (8:ℝ)^n / (n+1:ℝ)^9 ≤ (2:ℝ)^seqRank U n := by
  have h := wedge U act sym n hn
  rw [pow_mul] at h
  norm_num at h
  exact h

#print axioms tail
#print axioms rationalMix
#print axioms convexRegion
#print axioms upper
#print axioms fiber
#print axioms concavity
#print axioms affineBound
#print axioms separate
#print axioms fenchel
#print axioms usc
#print axioms orbitCount
#print axioms barycenter
#print axioms nonvanishing
#print axioms blocks
#print axioms orbitBound
#print axioms logSmall
#print axioms valid
#print axioms super
#print axioms widthLimit
#print axioms two
#print axioms gaussianRatio
#print axioms wedge
#print axioms gaussianLimit
#print axioms chooseMono
#print axioms chooseEntropy
#print axioms oddGap
#print axioms digitBound
#print axioms recover
#print axioms tight
#print axioms distinctSlices
#print axioms matroidWidth
#print axioms triple
end Sectors
