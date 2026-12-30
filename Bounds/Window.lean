module

public import Bounds.PoleProof
public import Bounds.Rankin
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A uniform explicit range in which no estimates on the critical line are needed. -/
public section
namespace Explicit

theorem wideWindow (k : ℕ) (x : ℝ) (hk : 5 ≤ k) (hx : 2 ≤ x)
    (hu : x ≤ (3000:ℝ)^(2*(k+2))) : 1 ≤ h k x := by
  have hx' : 0 < x := by linarith
  have hb := B_ge_four hk hx
  have hb' : 0 < B k x := by linarith
  have hB : 1 ≤ B k x ^ gQ k :=
    Real.one_le_rpow (by linarith) (by unfold gQ; positivity)
  have hR : 0 < R k x := by unfold R; positivity
  have htop : x ^ gT k ≤ (3000:ℝ)^6 := by
    apply (Real.rpow_le_rpow hx'.le hu (by unfold gT; positivity : 0 ≤ gT k)).trans_eq
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 3000)]
    have hp : 0 < (k:ℝ) + 2 := by positivity
    rw [show ((2*(k+2):ℕ):ℝ) * gT k = 6 by unfold gT; push_cast; field_simp; ring]
    norm_num
  have hr : R k x ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < (3000:ℝ)^6 * B k x ^ gQ k)).mpr
    rw [one_mul]
    exact htop.trans (le_mul_of_one_le_right (by positivity) hB)
  apply (le_div_iff₀ hR).mpr
  linarith [Nat.cast_nonneg (α := ℝ) k]

theorem wideBound (k : ℕ) (x : ℝ) (hk : 5 ≤ k) (hx : 2 ≤ x)
    (hw : 1 ≤ h k x) :
    |piltzError k x| ≤ 8 * ((k:ℝ)+2) * 3000^6 * x ^ (((k:ℝ)-1)/((k:ℝ)+2)) *
      (Real.exp 1 * B k x)^(k-1) * B k x ^ (6/((k:ℝ)+2)) :=
  generalBound piltzSummatory mainReal k x hk hx (countSize k x hk hx)
    (mainFromPole k x hk hx poleEstimate) (fun hl => False.elim (not_lt.mpr hw hl))

end Explicit
