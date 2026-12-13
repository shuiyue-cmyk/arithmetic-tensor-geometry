module
public import Arc
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Tactic.GCongr

@[expose] public section
noncomputable section
open Central Arc Real Finset Filter
open scoped Topology Classical
namespace Robust

abbrev lg := Real.logb 2
abbrev Tensor (d : ℕ) (Y R : Type) := (Fin d → Y) → R
def padded {d : ℕ} {Y : Type} [Inhabited Y] (x : Fin d → Y) : Word Y :=
  fun i => if h : i < d then x ⟨i,h⟩ else default

def sample {X R Y : Type} [CommSemiring R] [Inhabited Y] (d : ℕ)
    (u : Gate X R) (p : ℕ → Y → X) : Tensor d Y R :=
  fun x => coef u 0 d (fun i => p i (padded x i))

def target (n m : ℕ) : ℝ := (2:ℝ)*m*lg n
def growth (n m : ℕ) := (n:ℝ)^(exponent m*m)

/-- Two independent spectral inputs. Transport is stated on arbitrary products
of functions of a window and its complement. A zero summand can be omitted.
The parameter n is the dimension AFTER coordinate sampling. -/
structure Spectrum (m n : ℕ) (Y R : Type) [Inhabited Y] [CommSemiring R] where
  P : Tensor (2*m) Y R → ℝ
  transport : ∀ a k : ℕ, a+k ≤ 2*m → band (2*m) k →
    ∀ A B : Word Y → R,
    (∀ x y, (∀ i, a ≤ i → i < a+k → x i = y i) → A x = A y) →
    Outside a k B →
    P (fun x => A (padded x) * B (padded x)) ≤
      (chords (mesh m) k + chords (mesh m) (2*m-k))*lg n
  sumRule : ∀ {ι : Type} (S : Finset ι) (A : ι → Tensor (2*m) Y R)
    (W : ℝ) (N : ℕ), 0 < N → S.card ≤ N → 0 ≤ W → (∀ i ∈ S, P (A i) ≤ W) →
    P (fun x => ∑ i ∈ S, A i x) ≤ W + π * lg N

variable {X R Y : Type} [CommSemiring R] [Inhabited Y] {m n s L : ℕ}
lemma two : (1:ℝ) < 2 := by norm_num

def Budget (u : Gate X R) (m L s : ℕ) : Prop :=
  ∃ U, Covers (2*m) U u ∧ U.card*(2*m) ≤ L*s

theorem general (u : Gate X R) (m : ℕ) (cost : (nodes u).card ≤ s) :
    Budget u m (2*m*(2*m+1)) s := by
  obtain ⟨U,h,c⟩ := generalSize u (2*m)
  refine ⟨U,h,?_⟩
  calc
    _ ≤ (s*(2*m+1))*(2*m) := by gcongr; exact c.trans (Nat.mul_le_mul_right _ cost)
    _ = _ := by ring

theorem graded (u : Gate X R) (m : ℕ) (cost : (nodes u).card ≤ s)
    (deg : Gate X R → ℕ) (h : ∀ v ∈ nodes u, ∀ a k x, coef v a k x ≠ 0 → k = deg v) :
    Budget u m (2*m) s := by
  obtain ⟨U,h,c⟩ := homogeneousSize u (2*m) deg h
  exact ⟨U,h,by rw [Nat.mul_comm (2*m)]; exact Nat.mul_le_mul_right _ (c.trans cost)⟩

theorem spectralUpper (hm : 2 ≤ m) (hn : 2 ≤ n) (sp : Spectrum m n Y R)
    (u : Gate X R) (p : ℕ → Y → X) (h : Budget u m L s) (hp : 0 < L*s) :
    sp.P (sample (2*m) u p) ≤ kappa m*m*lg n + π * lg (L*s:ℕ) := by
  obtain ⟨U,hu,hc⟩ := h
  obtain ⟨rep,bound⟩ := decomposition (d := 2*m) (by omega) u hu
  obtain ⟨A,B,ha,hb,eq⟩ := restrictRep rep p
  let S := slots (2*m) U
  let F : Slot X R → Tensor (2*m) Y R := fun t x => A t (padded x) * B t (padded x)
  have e : sample (2*m) u p = fun x => ∑ t ∈ S, F t x := funext fun x => eq (padded x)
  rw [e]
  have hk0 : 0 ≤ kappa m := by
    unfold kappa
    exact div_nonneg (by nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 3)])
      (mul_nonneg (by positivity) (meshPos hm).le)
  have hl : 0 ≤ lg n := logb_nonneg two (by exact_mod_cast (show 1 ≤ n by omega))
  apply sp.sumRule S F _ _ hp (bound.trans hc) (by positivity)
  intro t ht
  obtain ⟨_,hk,hok⟩ := mem_filter.mp ht
  exact (sp.transport _ _ hok hk _ _ (ha t) (hb t)).trans
    (mul_le_mul_of_nonneg_right (chordBound hm hk)
      (logb_nonneg two (by exact_mod_cast (show 1 ≤ n by omega))))

def Upper (m n L s : ℕ) (P : ℝ) : Prop :=
  P ≤ kappa m*m*lg n + π * lg (L*s:ℕ)

theorem penalized {P t : ℝ} (hn : 2 ≤ n) (hl : 0 < L) (hs : 0 < s)
    (upper : Upper m n L s P) (lower : target n m ≤ P + π*t) :
    growth n m * (2:ℝ)^(-t) / L ≤ s := by
  have hn' : 0 < (n:ℝ) := by positivity
  have el : lg (growth n m) = exponent m*m*lg n :=
    logb_rpow_eq_mul_logb_of_pos hn'
  have ep : π * lg (growth n m) = (2-kappa m)*m*lg n := by
    rw [el]
    unfold exponent
    have := pi_pos
    field_simp
  have diff : lg (growth n m) - t ≤ lg (L*s:ℕ) := by
    apply le_of_mul_le_mul_left _ pi_pos
    unfold Upper at upper
    unfold target at lower
    linarith
  rw [div_le_iff₀ (by positivity), mul_comm (s:ℝ), ← Nat.cast_mul]
  have gp : 0 < growth n m := by unfold growth; positivity
  rw [← logb_le_logb two (by positivity) (by positivity),
    logb_mul gp.ne' (by positivity), logb_rpow (by norm_num) (by norm_num)]
  exact diff

theorem correlation {P γ : ℝ} (hn : 2 ≤ n) (hl : 0 < L) (hs : 0 < s)
    (upper : Upper m n L s P) (hg : 0 < γ)
    (atg83 : target n m ≤ P + π * lg ((γ^2)⁻¹)) :
    γ^2 * growth n m / L ≤ s := by
  have b := penalized hn hl hs upper atg83
  unfold lg at b
  rw [logb_inv,neg_neg,rpow_logb (by norm_num) (by norm_num) (by positivity),
      mul_comm (growth n m)] at b
  exact b

theorem border (γ : ℕ → ℝ) (lim : Tendsto γ atTop (𝓝 1))
    (h : ∀ᶠ i in atTop, (γ i)^2 * growth n m / L ≤ s) :
    growth n m / L ≤ s := by
  simpa using le_of_tendsto (((lim.pow 2).mul_const (growth n m)).div_const (L:ℝ)) h

theorem noiseCosine {x y z ε : ℝ} (hx : 0 < x) (hy : 0 < y)
    (he : x^2 + y^2 - 2*z ≤ (ε*y)^2) :
    1-ε^2 ≤ (z/(x*y))^2 := by
  rw [div_pow,le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left he (sq_nonneg x), sq_nonneg (x^2-z)]

def H (a b : ℝ) := -((1-a-b)*lg (1-a-b)+a*lg a+b*lg b)
def loss (a b : ℝ) := H a b / (1-a-b)

lemma entropyTerm {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    -x*log x ≤ -x*log y + y-x := by
  rcases hx.eq_or_lt with h|h
  · subst x; simpa using hy.le
  have h1 := Real.log_le_sub_one_of_pos (div_pos hy h)
  rw [log_div hy.ne' h.ne'] at h1
  have h2 := mul_le_mul_of_nonneg_right h1 h.le
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ h.ne'] at h2
  linarith

/-- Required when the norm error is given by an upper bound, in particular
after projection. Entropy itself need not be monotone. -/
theorem lossMono {a c b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hac : a ≤ c)
    (hc : 0 < 1-c-b) : loss a b ≤ loss c b := by
  rcases hac.eq_or_lt with e|e
  · rw [e]
  have hc0 : 0 < c := by linarith
  have hat : 0 < 1-a-b := by linarith
  have hlc := log_nonpos hc0.le (show c ≤ 1 by linarith)
  have hlb := log_nonpos hb (show b ≤ 1 by linarith)
  have d1 := entropyTerm ha hc0
  have d2 := entropyTerm hat.le hc
  unfold loss H lg logb
  rw [div_le_div_iff₀ hat hc]
  apply le_of_mul_le_mul_right _ (log_pos two)
  have h1 : (1-a-b)*log (1-a-b) + a*log a ≥
      (1-a-b)*log (1-c-b)+a*log c := by linarith
  have h2 := mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (sub_nonneg.mpr e.le) (sub_nonneg.mpr (show b ≤ 1 by linarith))) hlc
  have h3 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (sub_nonneg.mpr e.le) hb) hlb
  have := log_pos two
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right h1 hc.le]

theorem twoErrors {a b c P : ℝ} (hn : 2 ≤ n) (hl : 0 < L) (hs : 0 < s)
    (upper : Upper m n L s P) (ha : 0 ≤ a) (hb : 0 ≤ b) (hac : a ≤ c)
    (hc : 0 < 1-c-b) (atg81 : (1-a-b)*(target n m - P) ≤ π * H a b) :
    growth n m * (2:ℝ)^(-loss c b) / L ≤ s := by
  apply penalized hn hl hs upper
  rw [← sub_le_iff_le_add']
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (lossMono ha hb hac hc) pi_pos.le)
  rw [loss, ← mul_div_assoc, le_div_iff₀ (by linarith : 0 < 1-a-b), mul_comm]
  exact atg81


theorem numeric {γ : ℝ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (h : γ^2 * growth n m / L ≤ s) :
    γ^2 * (n:ℝ)^(0.10928*m : ℝ) / L ≤ s := by
  refine le_trans ?_ h
  unfold growth
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have he := (uniformExponent hm).le
  gcongr

/-- This theorem applies directly to a general circuit or a position-wise
slice of it, without a restriction on degrees at internal gates. -/
theorem generalCorrelation (hm : 2 ≤ m) (hn : 2 ≤ n) (hs : 0 < s)
    (sp : Spectrum m n Y R) (u : Gate X R) (p : ℕ → Y → X) (cost : (nodes u).card ≤ s)
    {γ : ℝ} (hg : 0 < γ)
    (atg83 : target n m ≤ sp.P (sample (2*m) u p) + π * lg ((γ^2)⁻¹)) :
    γ^2 * growth n m / ((2*m*(2*m+1):ℕ):ℝ) ≤ s :=
  correlation hn (by positivity) hs
    (spectralUpper hm hn sp u p (general u m cost) (by positivity)) hg atg83

theorem generalErrors (hm : 2 ≤ m) (hn : 2 ≤ n) (hs : 0 < s)
    (sp : Spectrum m n Y R) (u : Gate X R) (p : ℕ → Y → X) (cost : (nodes u).card ≤ s)
    {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hac : a ≤ c) (hc : 0 < 1-c-b)
    (atg81 : (1-a-b)*(target n m - sp.P (sample (2*m) u p)) ≤ π * H a b) :
    growth n m * (2:ℝ)^(-loss c b) / ((2*m*(2*m+1):ℕ):ℝ) ≤ s :=
  twoErrors hn (by positivity) hs
    (spectralUpper hm hn sp u p (general u m cost) (by positivity)) ha hb hac hc atg81

#print axioms two
#print axioms general
#print axioms graded
#print axioms spectralUpper
#print axioms penalized
#print axioms correlation
#print axioms border
#print axioms noiseCosine
#print axioms entropyTerm
#print axioms lossMono
#print axioms twoErrors
#print axioms numeric
#print axioms generalCorrelation
#print axioms generalErrors
end Robust
