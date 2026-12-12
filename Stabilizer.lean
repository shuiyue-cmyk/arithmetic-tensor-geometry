module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import all Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.GCongr

/-! Quantitative reduction for the tripartite stabilizer witness. All logs in bits. -/
public section
noncomputable section
open Real
namespace Stabilizer

abbrev lg := Real.logb 2
def width : ℝ := 1 + √3
def loss (k : ℕ) : ℝ := (2 : ℝ) ^ (-((3 * √3 - 5) * k))
def budget (k m : ℕ) : ℝ := (m : ℝ) * (k / 2 + 1 / 4 : ℝ)
def block (n : ℕ) := ⌈6 * lg n⌉₊
def copies (n : ℕ) := n / (7 * block n)

theorem phase (x y z : Bool) :
    4 * (x.toNat : ℤ) * y.toNat * z.toNat =
    (x.toNat : ℤ) + y.toNat + z.toNat - (x ^^ y).toNat -
      (y ^^ z).toNat - (z ^^ x).toNat + (x ^^ y ^^ z).toNat := by
  cases x <;> cases y <;> cases z <;> decide

theorem fredkin (c x y : Bool) :
    let u := x ^^ y
    let v := y ^^ (c && u)
    (u ^^ v, v) = if c then (y,x) else (x,y) := by
  cases c <;> cases x <;> cases y <;> decide

/-- Errors measured after renormalizing the equiprobable measurement branches. -/
theorem goodBranch {ι : Type} [Fintype ι] [Nonempty ι] (e : ι → ℝ) {δ : ℝ}
    (hd : 0 ≤ δ) (h : ∑ i, e i ^ 2 ≤ Fintype.card ι * δ ^ 2) :
    ∃ i, e i ≤ δ := by
  by_contra! bad
  have hh : ∑ _i : ι, δ ^ 2 < ∑ i, e i ^ 2 :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => by nlinarith [bad i]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hh
  exact (not_lt_of_ge h) hh

structure Normal (k m : ℕ) where
  ab : ℕ
  bc : ℕ
  ca : ℕ
  g : ℕ
  A : ab + ca + g ≤ m * (k + 1)
  B : ab + bc + g ≤ m * k
  C : bc + ca + g ≤ m * (2*k)

def Normal.value {k m} (s : Normal k m) : ℝ :=
  (s.ab : ℝ) + s.bc + s.ca + 3/2 * s.g

theorem normalBound {k m} (s : Normal k m) :
    s.value ≤ (m : ℝ) * (4*k+1) / 2 := by
  unfold Normal.value
  have t : 2 * (s.ab + s.bc + s.ca) + 3 * s.g ≤ m * (4*k+1) := by
    nlinarith [s.A, s.B, s.C]
  have t' : 2 * ((s.ab : ℝ) + s.bc + s.ca) + 3 * s.g ≤ (m : ℝ) * (4*k+1) := by
    exact_mod_cast t
  linarith

lemma two : (1 : ℝ) < 2 := by norm_num

lemma entropy {ε : ℝ} (hε : 0 ≤ ε) (hu : ε ≤ 0.04) :
    let a := lg (1 + 3*ε)
    0 < 1-a ∧ Real.binEntropy a / Real.log 2 ≤ 1-a := by
  intro a
  have ha : 0 ≤ a := logb_nonneg two (by linarith)
  have hb : a ≤ 1/5 := by
    have u : (1 + 3*ε)^5 ≤ (2:ℝ) := calc
      _ ≤ (1.12 : ℝ)^5 := by gcongr; linarith
      _ ≤ _ := by norm_num
    have t := logb_le_logb_of_le two (by positivity) u
    rw [logb_pow, logb_self_eq_one two] at t
    norm_num at t
    unfold a lg
    linarith
  have hm := binEntropy_strictMonoOn.monotoneOn
      (show a ∈ Set.Icc (0:ℝ) (2⁻¹) from ⟨ha, by linarith⟩)
      (show (1/5:ℝ) ∈ Set.Icc (0:ℝ) (2⁻¹) by constructor <;> norm_num) hb
  have t : log 5 + 4 * log (5/4) ≤ 4 * log 2 := by
    have u := Real.log_le_log (by norm_num : (0:ℝ) < 5 * (5/4)^4)
      (by norm_num : (5:ℝ) * (5/4)^4 ≤ 2^4)
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow] at u
    norm_num at u
    exact u
  have ht : binEntropy (1/5) ≤ (1-1/5) * log 2 := by
    rw [binEntropy, show ((1/5:ℝ)⁻¹) = 5 by norm_num,
      show ((1-1/5:ℝ)⁻¹) = 5/4 by norm_num]
    linarith
  exact ⟨by linarith, (div_le_iff₀ (log_pos two)).mpr
    (hm.trans (ht.trans (mul_le_mul_of_nonneg_right (by linarith) (log_pos two).le)))⟩

lemma err {k m : ℕ} (hk : 7 ≤ k) (hm : 1 ≤ m) {δ : ℝ} (hd : 0 ≤ δ)
    (ht : δ ≤ 1/10 * (2:ℝ) ^ (-budget k m)) :
    (2:ℝ)^((m:ℝ)/2+1) * δ + (2:ℝ)^(2*budget k m) * δ^2 ≤ 0.04 := by
  have hk' : (7:ℝ) ≤ k := by exact_mod_cast hk
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have he : (m:ℝ)/2+1-budget k m ≤ -2 := by
    unfold budget
    nlinarith
  have hu : (2:ℝ)^((m:ℝ)/2+1) * δ ≤ 1/10 * (2:ℝ)^(-(2:ℝ)) := calc
    _ ≤ (2:ℝ)^((m:ℝ)/2+1) * (1/10 * (2:ℝ)^(-budget k m)) := by gcongr
    _ = 1/10 * (2:ℝ)^((m:ℝ)/2+1-budget k m) := by
      rw [Real.rpow_sub (by norm_num : (0:ℝ)<2), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
      ring
    _ ≤ _ := by gcongr; norm_num
  have hv : (2:ℝ)^(2*budget k m) * δ^2 ≤ 1/100 := calc
    _ ≤ (2:ℝ)^(2*budget k m) * (1/10 * (2:ℝ)^(-budget k m))^2 := by gcongr
    _ = _ := by
      rw [mul_pow, ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
        mul_left_comm, ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
      rw [show 2 * budget k m + -budget k m * ((2:ℕ):ℝ) = 0 by push_cast; ring, Real.rpow_zero]
      norm_num
  rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), Real.rpow_two] at hu
  linarith

lemma parameters {n : ℕ} (hn : 4 ≤ n) :
    7 ≤ block n ∧ 7 * block n * copies n ≤ n ∧
      (1 + loss (block n)) ^ copies n - 1 ≤ 1/6 := by
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hl : (2:ℝ) ≤ lg n := (le_logb_iff_rpow_le two (by linarith)).mpr
    (by rw [Real.rpow_two]; linarith)
  have hc : 6 * lg n ≤ (block n : ℝ) := Nat.le_ceil _
  have hk : 7 ≤ block n := by exact_mod_cast (show (7:ℝ) ≤ block n by linarith)
  have hdiv : 7 * block n * copies n ≤ n := Nat.mul_div_le _ _
  refine ⟨hk, hdiv, ?_⟩
  have hsq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have h : 1/6 ≤ 3*√3 - 5 := by nlinarith [Real.sqrt_nonneg 3]
  have hx : loss (block n) ≤ (n:ℝ)⁻¹ := calc
    _ ≤ (2:ℝ)^(-lg n) := by
      apply Real.rpow_le_rpow_of_exponent_le two.le
      nlinarith [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) (block n))]
    _ = _ := by
      rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), Real.rpow_logb (by norm_num)
        (by norm_num) (by linarith : 0 < (n:ℝ))]
  have hc' : 7 * copies n ≤ n := le_trans
    (Nat.mul_le_mul_right _ (show 7 ≤ 7 * block n by omega)) hdiv
  have hc'' : 7 * (copies n : ℝ) ≤ n := by exact_mod_cast hc'
  set x := loss (block n)
  have xp : 0 ≤ x := by unfold x loss; positivity
  have hn0 : (0:ℝ) < n := by linarith
  have hx' : (copies n : ℝ) * x ≤ 1/7 := calc
    _ ≤ (copies n : ℝ) * (n:ℝ)⁻¹ := by gcongr
    _ ≤ _ := by rw [← div_eq_mul_inv, div_le_iff₀ hn0]; linarith
  have h1 : -x ≤ (1+x)⁻¹ - 1 := by
    rw [le_sub_iff_add_le, ← one_div, le_div_iff₀ (by positivity : 0 < 1+x)]
    nlinarith
  have h2 := one_add_mul_le_pow (show -2 ≤ (1+x)⁻¹ - 1 by
    linarith [inv_pos.mpr (show 0 < 1+x by positivity)]) (copies n)
  rw [add_sub_cancel, inv_pow] at h2
  have h3 : (6:ℝ)/7 ≤ 1 / (1+x)^copies n := by
    rw [one_div]
    nlinarith [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) (copies n))]
  rw [le_div_iff₀ (by positivity : 0 < (1+x)^copies n)] at h3
  linarith


def weight (k m : ℕ) : ℝ := m * (4*(k:ℝ)+2)
def unitScore (k m : ℕ) (h : ℝ) := (2:ℝ)^((h - weight k m)/width)

/-- Spectral data of a corrected branch. The recurrence bounds the normalized
nonempty SWAP terms after adding a copy. The two normal forms describe the
largest summand on each triangle (upper bounds suffice, including zero sums). -/
structure Branch (k m r : ℕ) (d : ℝ) where
  ε : ℝ
  nonneg : 0 ≤ ε
  contraction : ε ≤ (2:ℝ)^((m:ℝ)/2+1) * d + (2:ℝ)^(2*budget k m) * d^2
  P : ℝ
  H : Type
  z : H → ℝ
  rho : H → ℝ
  sup : IsLUB (Set.range z) P
  atg81 : let a := lg (1+3*ε)
          0 < 1-a → (1-a) * (weight k m - P) ≤ width * (binEntropy a / log 2)
  rest : H → ℕ → ℝ
  empty : ∀ i, rest i 0 = 0
  split : ∀ i j, j < m → rest i (j+1) ≤ rest i j * (1+loss k) + loss k
  triangle : ∀ i, unitScore k m (z i) ≤ unitScore k m (rho i) + rest i m
  stabilizers : ∀ i, ∃ a b : Normal k m,
      rho i ≤ (a.value + 3/2 * lg r) + (b.value + 3/2 * lg r)

theorem remainder {k m r d} (b : Branch k m r d) (i : b.H) (j : ℕ) (hj : j ≤ m) :
    b.rest i j ≤ (1+loss k)^j - 1 := by
  induction j with
  | zero => simp [b.empty]
  | succ j ih =>
    refine (b.split i j hj).trans ?_
    have hx : 0 ≤ loss k := by unfold loss; positivity
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_right (ih (by omega)) (show 0 ≤ 1+loss k by positivity)]

theorem lower {k m r d} (b : Branch k m r d) (hε : b.ε ≤ 0.04)
    (hr : (1 + loss k)^m - 1 ≤ 1/6) (rp : 0 < r) :
    (2:ℝ)^((m:ℝ)/3-2) ≤ r := by
  have wp : 0 < width := by unfold width; positivity
  have wu : width ≤ 3 := by
    unfold width
    nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  obtain ⟨hp, he⟩ := entropy b.nonneg hε
  have pl : weight k m - b.P ≤ width := by
    apply le_of_mul_le_mul_left _ hp
    exact (b.atg81 hp).trans (by rw [mul_comm _ width]; gcongr)
  rw [← Real.le_logb_iff_rpow_le two (by positivity)]
  by_contra! bad
  have pu : b.P ≤ weight k m - (11/10)*width := by
    apply b.sup.2
    rintro _ ⟨i, rfl⟩
    obtain ⟨a,c,hac⟩ := b.stabilizers i
    have hρ : unitScore k m (b.rho i) ≤ 1/4 := by
      rw [show (1/4:ℝ) = (2:ℝ)^(-(2:ℝ)) by
        rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), Real.rpow_two]; norm_num]
      apply Real.rpow_le_rpow_of_exponent_le two.le
      rw [div_le_iff₀ wp]
      unfold lg at hac
      unfold weight
      linarith [normalBound a, normalBound c]
    have hZ : unitScore k m (b.z i) ≤ 5/12 := by
      linarith [b.triangle i, remainder b i m le_rfl]
    have cmp : (5/12:ℝ) ≤ (2:ℝ)^(-(11/10:ℝ)) := by
      rw [← Real.logb_le_iff_le_rpow two (by norm_num)]
      have h := Real.logb_le_logb_of_le two (by norm_num : (0:ℝ) < (5/12)^10)
        (by norm_num : (5/12:ℝ)^10 ≤ (2^11)⁻¹)
      rw [logb_pow, logb_inv, logb_pow, logb_self_eq_one two] at h
      norm_num at h
      linarith
    have hz := (Real.rpow_le_rpow_left_iff two).mp (hZ.trans cmp)
    rw [div_le_iff₀ wp] at hz
    linarith
  linarith

/-- Circuit interface. Branches are indexed by the n measurement bits.
The energy sum is the isometry law after multiplying amplitudes by 2^(n/2). -/
structure Injection (n r : ℕ) (δ : ℝ) where
  error : (Fin n → Bool) → ℝ
  positive : ∀ i, 0 ≤ error i
  energy : ∑ i, error i ^ 2 ≤ Fintype.card (Fin n → Bool) * δ ^ 2
  corrected : ∀ i, error i ≤ δ → Branch (block n) (copies n) r (error i)

/-- Theorem 1.1, uniform over all approximate decompositions with the stated interfaces. -/
theorem rankBound {n r : ℕ} {δ : ℝ} (hn : 4 ≤ n) (rp : 0 < r) (hd : 0 ≤ δ)
    (ht : δ ≤ 1/10 * (2:ℝ)^(-budget (block n) (copies n)))
    (inj : Injection n r δ) :
    (2:ℝ)^((copies n : ℝ)/3-2) ≤ r := by
  obtain ⟨hk, _, hr⟩ := parameters hn
  by_cases hm : copies n = 0
  · exact (Real.rpow_le_one_of_one_le_of_nonpos two.le (by simp [hm])).trans
      (by exact_mod_cast (show 1 ≤ r from rp))
  obtain ⟨i, hi⟩ := goodBranch inj.error hd inj.energy
  let b := inj.corrected i hi
  exact lower b (b.contraction.trans
    (err hk (by omega) (inj.positive i) (hi.trans ht))) hr rp

abbrev Bits (n : ℕ) := Fin n → Bool
abbrev State (n : ℕ) := Bits n → ℂ

/-- Clifford orbit of the zero ket, with global scalars absorbed in coefficients. -/
inductive StabilizerState (n : ℕ) : State n → Prop
  | start : StabilizerState n (fun x => if x = (fun _ => false) then 1 else 0)
  | phaseGate {ψ} (h : StabilizerState n ψ) (j : Fin n) :
      StabilizerState n (fun x => if x j then Complex.I * ψ x else ψ x)
  | hadamard {ψ} (h : StabilizerState n ψ) (j : Fin n) :
      StabilizerState n (fun x => (ψ (Function.update x j false) +
        (if x j then -1 else 1) * ψ (Function.update x j true)) / (√2 : ℝ))
  | cnot {ψ} (h : StabilizerState n ψ) (i j : Fin n) (hne : i ≠ j) :
      StabilizerState n (fun x => ψ (Function.update x j (x j ^^ x i)))

def magic (n : ℕ) : State n := fun x =>
  ∏ i, (if x i then (1 + Complex.I) / (√2 : ℝ) else 1) / (√2 : ℝ)

def feasible (n : ℕ) (δ : ℝ) (r : ℕ) : Prop :=
  0 < r ∧ ∃ (c : Fin r → ℂ) (s : Fin r → State n), (∀ j, StabilizerState n (s j)) ∧
    ∑ x, ‖(∑ j, c j * s j x) - magic n x‖ ^ 2 ≤ δ ^ 2

/-- The interface must work for *every* feasible length, independently of optimality. -/
theorem approximateRank {n r : ℕ} {δ : ℝ} (hn : 4 ≤ n) (hd : 0 ≤ δ)
    (ht : δ ≤ 1/10 * (2:ℝ)^(-budget (block n) (copies n)))
    (bridge : ∀ j, feasible n δ j → Nonempty (Injection n j δ))
    (optimal : IsLeast {j | feasible n δ j} r) :
    (2:ℝ)^((copies n : ℝ)/3-2) ≤ r := by
  have ok : feasible n δ r := optimal.1
  obtain ⟨inj⟩ := bridge r ok
  exact rankBound hn ok.1 hd ht inj

#print axioms approximateRank
#print axioms two
#print axioms phase
#print axioms fredkin
#print axioms goodBranch
#print axioms normalBound
#print axioms entropy
#print axioms err
#print axioms parameters
#print axioms remainder
#print axioms lower
#print axioms rankBound
end Stabilizer
