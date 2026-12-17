import Mathlib.Data.Int.Basic

/-! Three stages of the integer recurrence. All coordinates are signed integers.
The lemmas use the actual four signs, including the exceptional multiplier
in the second coordinate at the switch. -/
namespace TwoRows

inductive Digit where
  | pp | mp | pm | mm
  deriving DecidableEq

open Digit

structure Row where
  a : ℤ
  b : ℤ
  d : ℤ
  deriving DecidableEq

def Key (x y : Row) : Prop :=
  x.a = y.a ∧ x.b = y.b ∧ (x.d = y.d ∨ x.d = -y.d)

def X (x y : Row) : Prop :=
  x.a = y.a ∧ x.b = -y.b ∧ x.d = y.d

def Z (x y : Row) : Prop :=
  x.a = -y.a ∧ x.b = y.b ∧ x.d = -y.d

def W (x y : Row) : Prop :=
  x.a = -y.a ∧ x.b = -y.b ∧ x.d = -y.d

def Par (x y : Row) : Prop := x.a % 2 = y.a % 2 ∧ x.b % 2 = y.b % 2

def grow (x : Row) : Digit → Row
  | pp => ⟨2*x.a+1, 2*x.b+1, 2*x.d⟩
  | mp => ⟨2*x.a-1, 2*x.b+1, 2*x.d⟩
  | pm => ⟨2*x.a+1, 2*x.b-1, 2*x.d⟩
  | mm => ⟨-2*x.a-1, -2*x.b-1, -2*x.d⟩

def turn (x : Row) : Digit → Row
  | pp => ⟨2*x.a+1, 2*x.b+1, 2*x.d⟩
  | mp => ⟨2*x.a-1, 2*x.b+1, 2*x.d⟩
  | pm => ⟨2*x.a+1, -2*x.b-1, 2*x.d⟩
  | mm => ⟨-2*x.a-1, 2*x.b-1, -2*x.d⟩

def hold (x : Row) (j : Digit) : Row := {grow x j with d := x.d}

set_option maxHeartbeats 1500000

theorem grow_key {x y : Row} {i j : Digit} (p : Par x y) (h : Key (grow x i) (grow y j)) :
    i = j ∧ Key x y := by
  unfold Par at p
  cases i <;> cases j <;> simp [Key, grow] at h ⊢ <;> omega

theorem turn_key {x y : Row} {i j : Digit} (p : Par x y) (h : Key (turn x i) (turn y j)) :
    i = j ∧ Key x y := by
  unfold Par at p
  cases i <;> cases j <;> simp [Key, turn] at h ⊢ <;> omega

theorem hold_key {x y : Row} {i j : Digit} (p : Par x y) (h : Key (hold x i) (hold y j)) :
    i = j ∧ Key x y := by
  unfold Par at p
  cases i <;> cases j <;> simp [Key, hold, grow] at h ⊢ <;> omega

theorem grow_forbidden {x y : Row} {i j : Digit} (p : Par x y)
    (h : X (grow x i) (grow y j) ∨ Z (grow x i) (grow y j)) : X x y ∨ Z x y := by
  unfold Par at p
  cases i <;> cases j <;> simp only [X, Z, grow] at h ⊢ <;> omega

theorem turn_forbidden {x y : Row} {i j : Digit} (p : Par x y)
    (h : W (turn x i) (turn y j)) : X x y ∨ Z x y := by
  unfold Par at p
  cases i <;> cases j <;> simp only [X, Z, W, turn] at h ⊢ <;> omega

theorem hold_forbidden {x y : Row} {i j : Digit} (p : Par x y)
    (h : W (hold x i) (hold y j)) : W x y ∨ (Key x y ∧ x.d = -y.d) := by
  unfold Par at p
  cases i <;> cases j <;> simp only [Key, W, hold, grow] at h ⊢ <;> omega

end TwoRows
