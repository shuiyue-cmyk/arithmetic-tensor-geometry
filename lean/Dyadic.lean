module
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr

/-! All norms are squared. A positive lower bound on the squared gain is
enough. No diagonalization of a real matrix is needed. -/
@[expose] public section
noncomputable section
namespace Dyadic
open Matrix Real
variable {n b q r : ℕ}

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
def Den (b : ℕ) (A : Mat n) := ∀ i j, ∃ z : ℤ, (2:ℝ)^b * A i j = z
def Divisible (q : ℕ) (A : Mat n) := ∀ i j, ∃ z : ℤ, A i j = (2:ℝ)^q * z
def energy (A : Mat n) := ∑ j, ∑ i, (A i j)^2
def Gain (M : Mat n) (g : ℝ) : Prop :=
  ∀ x : Fin n → ℝ, g * (x ⬝ᵥ x) ≤ (M *ᵥ x) ⬝ᵥ (M *ᵥ x)

theorem denMul {A B : Mat n} (ha : Den r A) (hb : Den b B) :
    Den (b+r) (A*B) := by
  intro i j
  choose a ea using ha
  choose c ec using hb
  refine ⟨∑ k, a i k * c k j, ?_⟩
  rw [Matrix.mul_apply, Finset.mul_sum, Int.cast_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Int.cast_mul, ← ea, ← ec, pow_add]
  ring

theorem divMul {A B : Mat n} (ha : Den r A) (hb : Divisible q B)
    (h : r ≤ q) : Divisible (q-r) (A*B) := by
  intro i j
  choose a ea using ha
  choose c ec using hb
  refine ⟨∑ k, a i k * c k j, ?_⟩
  rw [Matrix.mul_apply, Int.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Int.cast_mul, ← ea, ec, pow_sub₀ _ (by norm_num) h]
  field_simp

theorem relax {A : Mat n} (ha : Divisible q A) (h : b ≤ q) : Divisible b A := by
  intro i j
  obtain ⟨z,hz⟩ := ha i j
  refine ⟨2^(q-b)*z, ?_⟩
  rw [hz,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,← _root_.mul_assoc,← pow_add,Nat.add_sub_of_le h]

theorem energyGain {M : Mat n} {g : ℝ} (h : Gain M g) (A : Mat n) :
    g * energy A ≤ energy (M*A) := by
  unfold energy
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  simpa only [dotProduct, pow_two, Matrix.mul_apply, Matrix.mulVec] using h (fun i => A i j)

theorem gainOfGram {M : Mat n} {g : ℝ} (h : Mᵀ*M = g • (1 : Mat n)) :
    Gain M g := by
  intro x
  have he : x ⬝ᵥ (Mᵀ *ᵥ (M *ᵥ x)) = (M *ᵥ x) ⬝ᵥ (M *ᵥ x) := by
    rw [dotProduct_mulVec,vecMul_transpose]
  rw [mulVec_mulVec,h,smul_mulVec,one_mulVec,dotProduct_smul,smul_eq_mul] at he
  exact he.le

def penalty (ε : ℝ) := logb 2 (1 + ε / √(1-ε^2))

/-- ATG 2.1 on the identity, with Frobenius error expressed as squared energy. -/
def IdentityBound (n : ℕ) : Prop :=
  ∀ (Z G E : Mat n) (b q : ℕ) (ε : ℝ), 0 < q → 0 ≤ ε → ε < 1 →
    1 = Z+G+E → Den b Z → Divisible q G → energy E ≤ ε^2*n →
    (1-ε^2)*n*((q:ℝ)-penalty ε)/(q+b:ℝ) ≤ Z.rank

theorem transfer (atg : IdentityBound n) {M N Z G E : Mat n}
    (left : N*M = 1) (right : M*N = 1)
    (inv : Den r N) (hz : Den b Z) (hg : Divisible q G) (hq : r < q)
    (decomp : M = Z+G+E) {g ε : ℝ} (gp : 0 < g) (gain : Gain M g)
    (he : 0 ≤ ε) (hu : ε < 1) (small : energy E ≤ g*(ε^2*n)) :
    (1-ε^2)*n*((q:ℝ)-r-penalty ε)/(q+b:ℝ) ≤ Z.rank := by
  have id : 1 = N*Z+N*G+N*E := by
    have hd := congrArg (fun A => N*A) decomp
    simpa only [Matrix.mul_add,left] using hd
  have ec := energyGain gain (N*E)
  rw [← Matrix.mul_assoc,right,Matrix.one_mul] at ec
  have h := atg _ _ _ _ _ ε (Nat.sub_pos_of_lt hq) he hu id
    (denMul inv hz) (divMul inv hg hq.le) (le_of_mul_le_mul_left (ec.trans small) gp)
  rw [Nat.cast_sub hq.le,Nat.cast_add,show (q:ℝ)-r+(b+r:ℝ) = q+b by ring] at h
  exact h.trans (Nat.cast_le.mpr (Matrix.rank_mul_le_right N Z))

theorem scaledInverse {M : Mat n} (hm : Den 0 M) (r : ℕ) :
    Den r (((2:ℝ)^r)⁻¹ • Mᵀ) := by
  intro i j
  obtain ⟨z,hz⟩ := hm j i
  simp only [pow_zero,_root_.one_mul] at hz
  refine ⟨z,?_⟩
  rw [Matrix.smul_apply,Matrix.transpose_apply,smul_eq_mul,← _root_.mul_assoc,
    mul_inv_cancel₀ (by positivity),_root_.one_mul,hz]

theorem orthogonal (atg : IdentityBound n) {M Z G E : Mat n}
    (hm : Den 0 M) (gram : Mᵀ*M = (2:ℝ)^r • (1:Mat n))
    (hz : Den b Z) (hg : Divisible q G) (hq : r < q) (decomp : M = Z+G+E)
    {ε : ℝ} (he : 0 ≤ ε) (hu : ε < 1) (small : energy E ≤ (2:ℝ)^r*(ε^2*n)) :
    (1-ε^2)*n*((q:ℝ)-r-penalty ε)/(q+b:ℝ) ≤ Z.rank := by
  have h : (((2:ℝ)^r)⁻¹ • Mᵀ)*M = 1 := by
    rw [Matrix.smul_mul,gram,inv_smul_smul₀ (by positivity)]
  exact transfer atg h (mul_eq_one_comm.mp h) (scaledInverse hm r) hz hg hq decomp
    (by positivity) (gainOfGram gram) he hu small

theorem linear {R : ℝ} (hr : 2 ≤ r)
    (h : (1-(1/2:ℝ)^2)*n*((↑(2*r:ℕ):ℝ)-r-penalty (1/2))/((↑(2*r:ℕ):ℝ)+0) ≤ R) :
    3/16 * (n:ℝ) ≤ R := by
  have hp : penalty (1/2) ≤ 1 := by
    have hsq : 1/2 ≤ √(1-(1/2:ℝ)^2) := by
      nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 1-(1/2:ℝ)^2),sqrt_nonneg (1-(1/2:ℝ)^2)]
    rw [penalty,logb_le_iff_le_rpow (by norm_num) (by positivity),rpow_one]
    linarith [(div_le_one (by linarith : 0 < √(1-(1/2:ℝ)^2))).mpr hsq]
  push_cast at h
  have hr' : (2:ℝ) ≤ r := by exact_mod_cast hr
  refine le_trans ?_ h
  rw [le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg (α := ℝ) n),
    mul_le_mul_of_nonneg_right hr' (Nat.cast_nonneg (α := ℝ) n)]

theorem entryEnergy (A : Mat n) (i j : Fin n) : (A i j)^2 ≤ energy A := by
  have one : (A i j)^2 ≤ ∑ k, (A k j)^2 :=
    Finset.single_le_sum (f := fun k => (A k j)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  exact one.trans (Finset.single_le_sum (f := fun l => ∑ k, (A k l)^2)
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ j))

/-- Group opposite endpoints of a Hadamard network into row and column
indices. The local inverse on one side has denominator 2^r. -/
theorem wires {M Z G L : Mat n} (hm : Den 0 M)
    (gram : Mᵀ*M = (2:ℝ)^r • (1:Mat n))
    (hz : Den b Z) (hg : Divisible q G) (hq : 5*r ≤ q)
    (decomp : M = Z+G+L)
    (small : energy L ≤ (2:ℝ)^r * ((2:ℝ)^(4*r))⁻¹ ^ 2)
    (P : Mat n → ℝ) (w : ℝ)
    (inv : P ((((2:ℝ)^r)⁻¹ • Mᵀ)*Z) = P Z)
    (atg85 : ∀ U V W : Mat n, 1 = U+V+W → Den (b+r) U → Divisible (4*r) V →
      (∀ i j, |W i j| ≤ ((2:ℝ)^(4*r))⁻¹) → w ≤ P U) : w ≤ P Z := by
  let N := ((2:ℝ)^r)⁻¹ • Mᵀ
  have h : N*M = 1 := by
    unfold N
    rw [Matrix.smul_mul,gram,inv_smul_smul₀ (by positivity)]
  have hi := scaledInverse hm r
  have h' : M*N = 1 := mul_eq_one_comm.mp h
  have e : 1 = N*Z+N*G+N*L := by
    simpa only [Matrix.mul_add,h] using congrArg (fun A => N*A) decomp
  rw [← inv]
  apply atg85 _ _ _ e (denMul hi hz) (relax (divMul hi hg (by omega)) (by omega))
  intro i j
  have a := energyGain (gainOfGram gram) (N*L)
  rw [← Matrix.mul_assoc,h',Matrix.one_mul] at a
  have b := (entryEnergy (N*L) i j).trans (le_of_mul_le_mul_left (a.trans small) (by positivity))
  exact le_of_sq_le_sq (by rw [sq_abs]; exact b) (by positivity)

#print axioms denMul
#print axioms divMul
#print axioms relax
#print axioms energyGain
#print axioms gainOfGram
#print axioms transfer
#print axioms scaledInverse
#print axioms orthogonal
#print axioms linear
#print axioms entryEnergy
#print axioms wires
end Dyadic
