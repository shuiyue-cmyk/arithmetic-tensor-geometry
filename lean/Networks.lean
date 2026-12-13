module
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith

/-! The spectral part uses squared fidelity. Widths and capacities must be
measured in the same units. In the simplex case we divide both by √2. -/
@[expose] public section
noncomputable section
open Real Finset
namespace Networks
abbrev lg := logb 2
lemma two : (1:ℝ) < 2 := by norm_num

theorem bipartite {E : Type} [Fintype E] {a b n : ℕ}
    (parts : a+b = n) (edge : E ↪ Fin a × Fin b) :
    Fintype.card E ≤ n^2/4 := by
  have e : Fintype.card E ≤ a*b := by
    simpa using Fintype.card_le_of_injective edge edge.injective
  apply e.trans
  rw [Nat.le_div_iff_mul_le (by decide : 0 < 4), ← parts]
  nlinarith [sq_nonneg ((a:ℤ)-b)]

def cut (x y : Bool) : ℕ := if x = y then 0 else 1

theorem triangle (x y z : Bool) : cut x y + cut y z + cut z x ≤ 2 := by
  cases x <;> cases y <;> cases z <;> decide

theorem latticeEdges (L : ℕ) (hL : 2 ≤ L)
    (color : ℕ → ℕ → Bool) {boundary : ℕ} (hb : boundary ≤ 2*(L-1)) :
    (∑ a ∈ range (L-1), ∑ b ∈ range (L-1),
      (cut (color a b) (color (a+1) b) + cut (color (a+1) b) (color a (b+1)) +
      cut (color a (b+1)) (color a b))) + boundary ≤ 2*L*(L-1) := by
  calc
    _ ≤ (∑ _a ∈ range (L-1), ∑ _b ∈ range (L-1), (2:ℕ)) + 2*(L-1) :=
      Nat.add_le_add (sum_le_sum fun _ _ => sum_le_sum fun _ _ => triangle _ _ _) hb
    _ = _ := by
      simp only [sum_const,card_range,smul_eq_mul]
      generalize e : L-1 = l
      rw [show L = l+1 by omega]
      ring

theorem latticeTotal {L : ℕ} (hl : 2 ≤ L) :
    3*(L-1)^2 + 2*(L-1) = (3*L-1)*(L-1) := by
  generalize e : L-1 = l
  rw [show L = l+1 by omega,Nat.mul_add,Nat.mul_one,
    show 3*l+3-1 = 3*l+2 by omega]
  ring

/-- Optimize the log moment generating function estimate for a simplex. -/
theorem simplex {n μ : ℝ} (hn : 1 < n)
    (mgf : ∀ t : ℝ, 0 < t → t*μ ≤ log n + t^2/2) :
    √(2*π)*μ ≤ √(4*π*log n) := by
  have hl := log_pos hn
  let t := √(2*log n)
  have ht : 0 < t := by unfold t; positivity
  have hsq : t^2 = 2*log n := sq_sqrt (by positivity)
  have h : μ ≤ t := le_of_mul_le_mul_left (by nlinarith [mgf t ht]) ht
  refine (mul_le_mul_of_nonneg_left h (sqrt_nonneg _)).trans_eq ?_
  unfold t
  rw [← sqrt_mul (by positivity : (0:ℝ) ≤ 2*π)]
  congr 1
  ring

theorem ratio {n : ℕ} (hn : 3 ≤ n) :
    2 - 2/(n:ℝ) ≤ ((n.choose 2:ℕ):ℝ)/((n^2/4:ℕ):ℝ) := by
  have hn' : 4 ≤ n^2 := by nlinarith
  have hd : 0 < n^2/4 := by omega
  have h : 4*(↑(n^2/4:ℕ):ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast Nat.mul_div_le (n^2) 4
  have hnum : 2 * ((n.choose 2:ℕ):ℝ) = n*((n:ℝ)-1) := by
    have u : 2 * n.choose 2 = n*(n-1) := by
      have he := Nat.choose_succ_right_eq n 1
      simpa [Nat.mul_comm] using he
    have he := congrArg (fun k : ℕ => (k:ℝ)) u
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega)] at he
    norm_num at he
    exact he
  have hnn : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ (2-2/(n:ℝ)) * ((n:ℝ)^2/4) := by
      exact mul_le_mul_of_nonneg_left (by linarith)
        (sub_nonneg.mpr ((div_le_iff₀ hp).mpr (by linarith)))
    _ = (n:ℝ)*(n-1:ℝ)/2 := by field_simp; ring
    _ = _ := by linarith

variable {M : ℕ} {D d F W P C T : ℝ}

structure Test (M : ℕ) (F W C T : ℝ) where
  positive : 0 < M
  fidelity : 0 < F
  width : 0 ≤ W
  upperF : F ≤ 1
  score : Fin M → ℝ
  cost : ∀ i, score i ≤ C
  P : ℝ
  sumRule : ∀ u, (∀ i, score i ≤ u) → P ≤ u + W*lg M
  atg83 : T ≤ P + W*lg (1/F)

theorem combine (test : Test M F W C T) {U : ℝ} (hu : W ≤ U) :
    T ≤ C + U*lg (M/F) := by
  have hp := test.positive
  have hf := test.fidelity
  have h : 0 ≤ lg (M/F) := logb_nonneg two ((one_le_div hf).mpr
    (test.upperF.trans (by exact_mod_cast hp)))
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_right hu h))
  have he : lg (M/F) = lg M + lg (1/F) := by
    unfold lg
    rw [logb_div (by positivity) hf.ne',one_div,logb_inv]; ring
  rw [he]
  linarith [test.sumRule C test.cost,test.atg83]

theorem complete {n : ℕ} (hn : 3 ≤ n) (hd : 1 ≤ d)
    (test : Test M F W (((n^2/4:ℕ):ℝ)*lg D) ((n.choose 2:ℝ)*lg d))
    (width : W ≤ √(2*π*log n)) :
    (2-2/(n:ℝ))*lg d - √(2*π*log n)/((n^2/4:ℕ):ℝ)*lg (M/F)
      ≤ ((n.choose 2:ℝ)/((n^2/4:ℕ):ℝ))*lg d -
        √(2*π*log n)/((n^2/4:ℕ):ℝ)*lg (M/F) ∧
    ((n.choose 2:ℝ)/((n^2/4:ℕ):ℝ))*lg d -
        √(2*π*log n)/((n^2/4:ℕ):ℝ)*lg (M/F) ≤ lg D := by
  have hp : 0 < n^2/4 := by have : 4 ≤ n^2 := by nlinarith
                            omega
  refine ⟨sub_le_sub (mul_le_mul_of_nonneg_right (ratio hn) (logb_nonneg two hd)) le_rfl, ?_⟩
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← sub_div,div_le_iff₀ (by positivity)]
  linarith [combine test width]

theorem triangular {L : ℝ} (hl : 1 < L)
    (test : Test M F (2*(L-1)) (2*L*(L-1)*lg D) ((3*L-1)*(L-1)*lg d)) :
    (3*L-1)/(2*L)*lg d - lg (M/F)/L ≤ lg D := by
  have hp : 0 < L := by linarith
  field_simp
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hl)
  linarith [combine test le_rfl]


def deviation (L : ℕ) := ∑ j ∈ range L, |(2:ℝ)*j+1-L|

theorem outerPair (L : ℕ) :
    deviation (L+2) = deviation L + 2*((L:ℝ)+1) := by
  unfold deviation
  rw [sum_range_succ, sum_range_succ']
  push_cast
  have e (j : ℕ) : 2*((j:ℝ)+1)+1-(L+2:ℝ) = 2*j+1-L := by ring
  simp only [e, mul_zero, zero_add]
  rw [abs_of_nonpos (show (1:ℝ)-(L+2) ≤ 0 by linarith [Nat.cast_nonneg (α := ℝ) L]),
      abs_of_nonneg (show (0:ℝ) ≤ 2*L+1-L by linarith [Nat.cast_nonneg (α := ℝ) L])]
  ring

theorem gridDeviation (L : ℕ) :
    ((L:ℝ)^2-1)/4 ≤ deviation L/2 := by
  induction L using Nat.twoStepInduction with
  | zero => norm_num [deviation]
  | one => norm_num [deviation]
  | more n ih _ =>
    rw [outerPair]
    push_cast
    linarith

theorem centeredSum {V : Type} [Fintype V] (x : V → ℝ) :
    (∑ v, max (x v) 0) + (∑ v, max (-x v) 0) = ∑ v, |x v| := by
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rcases le_total (x i) 0 with h|h
  · simp [max_eq_right h, max_eq_left (neg_nonneg.mpr h),abs_of_nonpos h]
  · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h),abs_of_nonneg h]

theorem gridObstruction {k L A r α P D M : ℝ} (_hk : 0 < k) (hL : 2 ≤ L)
    (ha : 0 < A) (hr : 0 < r) (hex : 0 ≤ α)
    (mass : ℝ) (radius : √k/4 * (L^k / L) * (L^2-1) ≤ mass)
    (cuts : α * mass ≤ P)
    (wires : P ≤ A*r*L^k/2 * lg D + k*(L-1)*lg M) :
    α*√k/(2*A*r)*((L^2-1)/L) - 2*k*(L-1)/(A*r*L^k)*lg M ≤ lg D := by
  have hl : 0 < L := by linarith
  have e := (mul_le_mul_of_nonneg_left radius hex).trans (cuts.trans wires)
  have h : 0 < L^k := by positivity
  field_simp at e ⊢
  linarith

theorem branch {I : Type} [Fintype I] [Nonempty I] (p f : I → ℝ)
    (pos : ∀ i, 0 < p i) (norm : ∑ i, p i = 1)
    (avg : ∑ i, p i * f i = F) : ∃ i, F ≤ f i := by
  by_contra! h
  have e := sum_lt_sum_of_nonempty univ_nonempty
    (fun i _ => mul_lt_mul_of_pos_left (h i) (pos i))
  rw [avg, ← sum_mul, norm, one_mul] at e
  exact lt_irrefl _ e

theorem classicalBroadcast {I : Type} [Fintype I] [Nonempty I] (p f : I → ℝ)
    (pos : ∀ i, 0 < p i) (norm : ∑ i, p i = 1) (avg : ∑ i, p i * f i = F)
    (hf : 0 < F) (hw : 0 ≤ W) (P : I → ℝ)
    (edge : ∀ i, P i ≤ C)
    (atg : ∀ i, 0 < f i → T ≤ P i + W*lg (1/f i)) :
    T ≤ C + W*lg (1/F) := by
  obtain ⟨i,hi⟩ := branch p f pos norm avg
  have h := hf.trans_le hi
  exact (atg i h).trans (add_le_add (edge i)
    (mul_le_mul_of_nonneg_left (logb_le_logb_of_le two (by positivity)
      (one_div_le_one_div_of_le hf hi)) hw))

theorem coherentUpper (b : ℕ)
    (pieces : Fin (2^b) → ℝ) (edge : ∀ i, pieces i ≤ C)
    (sumRule : ∀ u, (∀ i, pieces i ≤ u) → P ≤ u + W*lg ((2^b:ℕ):ℝ)) :
    P ≤ C + W*b := by
  have h := sumRule C edge
  unfold lg at h
  push_cast at h
  rw [logb_pow,logb_self_eq_one two,mul_one] at h
  exact h

theorem coherentBroadcast {b : ℕ}
    (hu : P ≤ C + W*b) (atg : T ≤ P + W*lg (1/F)) :
    T ≤ C + W*(b + lg (1/F)) := by linarith

theorem opposite {b E : ℕ} {c error Z : ℝ}
    (hu : P ≤ √2*c + W*b) (scale : Z = P)
    (atg85 : 2*(E:ℝ)-error ≤ Z) :
    2*(E:ℝ)-error ≤ √2*c + W*b := by linarith



theorem codeBound {k L : ℕ} (hk : 0 < k) (hl : 2 ≤ L)
    {A r α mass M : ℝ} (ha : 0 < A) (hr : 0 < r) (hex : 0 ≤ α)
    (marginal : √(k:ℝ)*((L:ℝ)^(k:ℝ)/L)*(deviation L/2) ≤ mass)
    (cuts : α*mass ≤ P)
    (wires : P ≤ A*r*(L:ℝ)^(k:ℝ)/2 * lg D + k*(L-1:ℝ)*lg M) :
    α*√(k:ℝ)/(2*A*r)*(((L:ℝ)^2-1)/L) - 2*k*(L-1:ℝ)/(A*r*(L:ℝ)^(k:ℝ))*lg M ≤ lg D := by
  refine gridObstruction (by exact_mod_cast hk : (0:ℝ) < k) (by exact_mod_cast hl)
    ha hr hex mass ?_ cuts wires
  refine le_trans ?_ marginal
  convert mul_le_mul_of_nonneg_left (gridDeviation L)
    (show 0 ≤ √(k:ℝ)*((L:ℝ)^(k:ℝ)/L) by positivity) using 1
  ring

/-- Each individual cut admits its own allowed bipartite competitor. -/
theorem cutWitness {V : Type} (color : V → Bool) (E : Finset (V × V)) (d : ℕ) :
    ∃ H : Finset (V × V), H ⊆ E ∧ (∀ e ∈ H, color e.1 ≠ color e.2) ∧
      d^(H.filter (fun e => color e.1 ≠ color e.2)).card =
      d^(E.filter (fun e => color e.1 ≠ color e.2)).card := by
  refine ⟨E.filter (fun e => color e.1 ≠ color e.2), filter_subset _ _,
    fun _ h => (mem_filter.mp h).2, ?_⟩
  rw [Finset.filter_filter]
  simp



/-- With no edge transmissions, the classical fidelity is at most 2^(-b).
The coherent inequality permits fidelity one at the same target weight. -/
theorem zeroEdges {I : Type} [Fintype I] [Nonempty I] (p f : I → ℝ)
    (pos : ∀ i, 0 < p i) (norm : ∑ i, p i = 1) (avg : ∑ i, p i * f i = F)
    (hf : 0 < F) (hw : 0 < W) (P : I → ℝ) (b : ℕ)
    (edge : ∀ i, P i ≤ 0)
    (atg : ∀ i, 0 < f i → W*b ≤ P i + W*lg (1/f i)) :
    F ≤ ((2:ℝ)^b)⁻¹ ∧ W*b = 0 + W*(b + lg (1/1)) := by
  have h := classicalBroadcast p f pos norm avg hf hw.le P edge atg
  rw [zero_add] at h
  have hl := le_of_mul_le_mul_left h hw
  unfold lg at hl
  rw [one_div, logb_inv] at hl
  constructor
  · rw [← Real.logb_le_logb two hf (by positivity),logb_inv,logb_pow,logb_self_eq_one two]
    linarith
  · simp [lg]

#print axioms two
#print axioms bipartite
#print axioms triangle
#print axioms latticeEdges
#print axioms latticeTotal
#print axioms simplex
#print axioms ratio
#print axioms combine
#print axioms complete
#print axioms triangular
#print axioms outerPair
#print axioms gridDeviation
#print axioms centeredSum
#print axioms gridObstruction
#print axioms branch
#print axioms classicalBroadcast
#print axioms coherentUpper
#print axioms coherentBroadcast
#print axioms opposite
#print axioms codeBound
#print axioms cutWitness
#print axioms zeroEdges
end Networks
