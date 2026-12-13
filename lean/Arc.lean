module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
public import Central

/-! The sum of the two outer chords in an arc of k+2 sites is
4 sin ((k+1)t), where t is one quarter of the angular mesh. -/
@[expose] public section
noncomputable section
namespace Arc
open Real

def mesh (m : ℕ) := π / (4*(m:ℝ))
def kappa (m : ℕ) := (3 - √3) / ((m:ℝ) * sin (mesh m))
def exponent (m : ℕ) := (2 - kappa m) / π

def chords (t : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 0
  | j+2 => chords t j + 4 * sin ((j+1:ℝ)*t)

theorem telescope (t : ℝ) (k : ℕ) :
    chords t k * sin t ≤ 2 * (1 - cos (k*t)) := by
  induction k using Nat.twoStepInduction with
  | zero => simp [chords]
  | one => simpa [chords] using (cos_le_one t)
  | more j ih _ =>
    have h : cos (j*t) - cos ((j+2:ℝ)*t) = 2*sin ((j+1:ℝ)*t)*sin t := by
      rw [show (j:ℝ)*t = (j+1:ℝ)*t-t by ring,
          show (j+2:ℝ)*t = (j+1:ℝ)*t+t by ring, cos_sub, cos_add]
      ring
    rw [chords]
    push_cast
    linarith

theorem pairCos {x y : ℝ} (hs : x+y = π/2) (hx : π/6 ≤ x) (hy : π/6 ≤ y) :
    (√3+1)/2 ≤ cos x + cos y := by
  have h := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg ((x-y)/2))
    (show π/12 ≤ π by linarith [pi_pos])
    (abs_le.mpr ⟨by linarith, by linarith⟩)
  have hc : cos (π/12) ≤ cos ((x-y)/2) := by
    rcases le_total 0 ((x-y)/2) with e|e
    · rwa [abs_of_nonneg e] at h
    · rwa [abs_of_nonpos e, cos_neg] at h
  have he : (√3+1)/2 = cos (π/3) + cos (π/6) := by
    rw [cos_pi_div_six,cos_pi_div_three]; ring
  rw [he, cos_add_cos, cos_add_cos, hs, show (π/3+π/6:ℝ) = π/2 by ring,
      show (π/3-π/6)/2 = π/12 by ring]
  exact mul_le_mul_of_nonneg_left hc (by
    rw [show π/2/2 = π/4 by ring,cos_pi_div_four]; positivity)

theorem meshPos {m : ℕ} (hm : 2 ≤ m) : 0 < sin (mesh m) := by
  have h : (2:ℝ) ≤ m := by exact_mod_cast hm
  apply sin_pos_of_pos_of_lt_pi
  · unfold mesh; positivity
  · unfold mesh
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [pi_pos]

theorem chordBound {k m : ℕ} (hm : 2 ≤ m) (hb : Central.band (2*m) k) :
    chords (mesh m) k + chords (mesh m) (2*m-k) ≤ kappa m*m := by
  obtain ⟨ha,hb⟩ := hb
  let t := mesh m
  have hp : 0 < t := by unfold t mesh; positivity
  have hs : 2*(m:ℝ)*t = π/2 := by unfold t mesh; field_simp; norm_num
  have h1 : (2:ℝ)*m ≤ 3*k := by exact_mod_cast ha.le
  have h2 : (3:ℝ)*k ≤ 2*(2*m) := by exact_mod_cast hb
  have he : ((2*m-k:ℕ):ℝ) = 2*(m:ℝ)-k := by
    rw [Nat.cast_sub (by omega)]; push_cast; rfl
  have hc := pairCos (x := (k:ℝ)*t) (y := ((2*m-k:ℕ):ℝ)*t)
    (by rw [he]; linarith) (by nlinarith) (by rw [he]; nlinarith)
  have e : kappa m*m = (3-√3)/sin t := by
    have := meshPos hm
    unfold kappa t
    field_simp
  rw [e, le_div_iff₀ (meshPos hm)]
  change (chords t k + chords t (2*m-k)) * sin t ≤ _
  linarith [telescope t k, telescope t (2*m-k)]

theorem denominator {m : ℕ} (hm : 2 ≤ m) :
    √(2-√2) ≤ (m:ℝ)*sin (mesh m) := by
  have h : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hd : 2/(m:ℝ) ≤ 1 := (div_le_one (by positivity)).mpr h
  have hs := strictConcaveOn_sin_Icc.concaveOn.2
    (show (0:ℝ) ∈ Set.Icc 0 π from ⟨le_rfl,pi_pos.le⟩)
    (show π/8 ∈ Set.Icc 0 π from ⟨by positivity,by linarith [pi_pos]⟩)
    (sub_nonneg.mpr hd) (by positivity) (sub_add_cancel 1 (2/(m:ℝ)))
  simp only [smul_eq_mul,sin_zero,mul_zero,zero_add,sin_pi_div_eight] at hs
  rw [show 2/(m:ℝ)*(π/8) = mesh m by unfold mesh; field_simp; norm_num,
      show 2/(m:ℝ)*(√(2-√2)/2) = √(2-√2)/(m:ℝ) by ring,
      div_le_iff₀ (by positivity)] at hs
  rwa [mul_comm] at hs

theorem constantBound {m : ℕ} (hm : 2 ≤ m) : kappa m < 1.65668 := by
  have h2 : √2 ≤ 1.414214 := by nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have h3 : 1.73205 ≤ √3 := by
    nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 3), sqrt_nonneg 3]
  have hd : 0.76536 ≤ √(2-√2) := by
    nlinarith [sq_sqrt (show 0 ≤ 2-√2 by linarith), sqrt_nonneg (2-√2)]
  unfold kappa
  rw [div_lt_iff₀ (by have := meshPos hm; positivity)]
  linarith [denominator hm]

theorem uniformExponent {m : ℕ} (hm : 2 ≤ m) : 0.10928 < exponent m := by
  unfold exponent
  rw [lt_div_iff₀ pi_pos]
  linarith [constantBound hm,Real.pi_lt_d4]

#print axioms telescope
#print axioms pairCos
#print axioms meshPos
#print axioms chordBound
#print axioms denominator
#print axioms constantBound
#print axioms uniformExponent
end Arc
