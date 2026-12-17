import Packet.Lift
import Mathlib.Data.List.Range

/-! The three masks are the input. The packed coefficients are checked
by the defining signed sums and have no status as assumptions. -/
namespace TwoRows

abbrev Index := BitVec 6

def allIdx (p : Index → Bool) : Bool :=
  (List.range 64).all fun n => p (BitVec.ofNat 6 n)

theorem allIdx_spec (p : Index → Bool) (h : allIdx p = true) (x : Index) : p x = true := by
  have hv : x.toNat < 64 := x.toFin.isLt
  have a := List.all_eq_true.mp h x.toNat (List.mem_range.mpr hv)
  have hw : BitVec.ofNat 6 x.toNat = x := by
    rw [BitVec.toNat_eq, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hv
  exact hw ▸ (show p (BitVec.ofNat 6 x.toNat) = true from a)

def fMask : Nat := 0x5f046ccf4e365058
def gMask : Nat := 0x877778887888788e
def dMask : Nat := 0x3d3624ea819dd59e

def signAt (m x : Nat) : ℤ := if m.testBit x then -1 else 1

def chi (x : Index) (y : Nat) : ℤ :=
  let z := x.toNat &&& y
  if (z + (z >>> 1) + (z >>> 2) + (z >>> 3) + (z >>> 4) + (z >>> 5)) % 2 = 0
    then 1 else -1

def walsh (m : Nat) (x : Index) : ℤ :=
  ((List.range 64).map fun y => signAt m y * chi x y).sum

def restricted (x : Index) : ℤ :=
  ((List.range 64).map fun y => if dMask.testBit y then signAt fMask y * chi x y else 0).sum

def read5 (m : Nat) (x : Index) : ℤ := ((m >>> (5*x.toNat)) % 32 : Nat) - (16 : ℤ)

def seed (x : Index) : Row :=
  ⟨read5 0xa3210729ca8418cb4aca929ce852147394a8520c95956a3218b49caa321064290949ce8311452ace x,
   read5 0x9318e552965529655296552969318e9318e9318e552969318e9318e9318e552969318e9318e9318e x,
   read5 0x4d4ef8c6774c66f2c5738e56f6a56b6e77ba95fb6b6eb2c66b4b6f76b6eb8b5ef6d5f38e76f8d4ef x⟩

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

theorem masks_zero :
    signAt fMask 0 = 1 ∧ signAt gMask 0 = 1 ∧ dMask.testBit 0 = false := by
  decide +kernel

theorem checked_seed (x : Index) :
    2 * (seed x).a = -walsh fMask x ∧ 2 * (seed x).b = -walsh gMask x ∧
    (seed x).d = restricted x := by
  let p := fun y => decide (2 * (seed y).a = -walsh fMask y ∧
    2 * (seed y).b = -walsh gMask y ∧ (seed y).d = restricted y)
  have h : allIdx p = true := by unfold p; decide +kernel
  exact of_decide_eq_true (allIdx_spec p h x)

def RangeOK (u : Row) : Prop :=
  u.a % 2 = 0 ∧ u.b % 2 = 0 ∧ u.d % 2 = 1 ∧ -11 ≤ u.d ∧ u.d ≤ 11 ∧
  -6 ≤ u.b ∧ u.b ≤ 6 ∧ (u.b ≤ -2 ∨ 2 ≤ u.b)

instance (x : Row) : Decidable (RangeOK x) := by unfold RangeOK; infer_instance
instance (x y : Row) : Decidable (Key x y) := by unfold Key; infer_instance
instance (x y : Row) : Decidable (X x y) := by unfold X; infer_instance
instance (x y : Row) : Decidable (Z x y) := by unfold Z; infer_instance

theorem seed_range (x : Index) : RangeOK (seed x) := by
  have h : allIdx (fun y => decide (RangeOK (seed y))) = true := by decide +kernel
  exact of_decide_eq_true (allIdx_spec _ h x)

theorem seed_pairs (x y : Index) :
    (Key (seed x) (seed y) → x = y) ∧ ¬(X (seed x) (seed y) ∨ Z (seed x) (seed y)) := by
  let ck := fun i j => decide ((Key (seed i) (seed j) → i = j) ∧
    ¬(X (seed i) (seed j) ∨ Z (seed i) (seed j)))
  have h : allIdx (fun i => allIdx (ck i)) = true := by unfold ck; decide +kernel
  exact of_decide_eq_true (allIdx_spec (ck x) (allIdx_spec _ h x) y)

end TwoRows
