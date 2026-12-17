import Packet.Induction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Basic

/-! The small-diagonal regime. V is the magnitude of a Walsh coefficient.
The main comparison uses its odd parity, not a signed square-root choice
modulo a power of two. -/
namespace TwoRows

def deltaOK (H x : ℤ) : Prop := H - 1 ≤ |x| ∧ |x| ≤ 11*H+1

def disc (d v : ℤ) : ℤ := d^2+4*v^2

theorem spread {H x y : ℤ} (hh : 2 ≤ H) (hx : deltaOK H x) (hy : deltaOK H y) :
    x^2 - y^2 ≤ 120*H^2+24*H := by
  have up := pow_le_pow_left₀ (abs_nonneg x) hx.2 2
  have lo := pow_le_pow_left₀ (by omega : 0 ≤ H-1) hy.1 2
  rw [sq_abs] at up lo
  nlinarith

theorem gap_one {H V W d e : ℤ} (hh : 2 ≤ H)
    (hW : 8*H^2+1 ≤ W) (hgap : W+2 ≤ V)
    (hd : deltaOK H d) (he : deltaOK H e) :
    disc e W < disc d V := by
  have hp := spread hh he hd
  have hm := pow_le_pow_left₀ (by nlinarith [sq_nonneg H] : 0 ≤ W+2) hgap 2
  unfold disc
  nlinarith [sq_nonneg (2*H-3)]

theorem gap {H v w d e : ℤ} (hh : 2 ≤ H)
    (hv : 8*H^2+1 ≤ |v|) (hw : 8*H^2+1 ≤ |w|)
    (pv : v%2=1) (pw : w%2=1)
    (hd : deltaOK H d) (he : deltaOK H e)
    (h : disc d v = disc e w) : |v| = |w| ∧ |d| = |e| := by
  have eq : disc d |v| = disc e |w| := by simp only [disc, sq_abs] at h ⊢; exact h
  have ev : |v| = |w| := by
    have ov : |v| % 2 = 1 := by rw [abs_eq_max_neg]; omega
    have ow : |w| % 2 = 1 := by rw [abs_eq_max_neg]; omega
    rcases lt_trichotomy |v| |w| with lt | eqv | gt
    · exact False.elim ((gap_one hh hv (by omega : |v|+2 ≤ |w|) he hd).ne eq)
    · exact eqv
    · exact False.elim ((gap_one hh hw (by omega : |w|+2 ≤ |v|) hd he).ne eq.symm)
  rw [ev] at eq
  unfold disc at eq
  exact ⟨ev, (sq_eq_sq_iff_abs_eq_abs d e).mp (by linarith)⟩

end TwoRows
