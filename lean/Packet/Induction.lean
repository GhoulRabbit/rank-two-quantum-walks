import Packet.Seed

/-! Arbitrarily many growing and frozen-coordinate steps around one turn. -/
namespace TwoRows

variable {ι : Type}

structure Regular (c : ι → Row) : Prop where
  par : ∀ x y, Par (c x) (c y)
  nz : ∀ x, (c x).d ≠ 0
  unique : ∀ x y, Key (c x) (c y) → x = y

def Before (c : ι → Row) : Prop :=
  Regular c ∧ ∀ x y, ¬ (X (c x) (c y) ∨ Z (c x) (c y))

def After (c : ι → Row) : Prop :=
  Regular c ∧ ∀ x y, ¬ W (c x) (c y)

def lift (t : Row → Digit → Row) (c : ι → Row) (x : ι × Digit) : Row :=
  t (c x.1) x.2

theorem initial : Before seed := by
  refine ⟨⟨?_, ?_, fun x y => (seed_pairs x y).1⟩, fun x y => (seed_pairs x y).2⟩
  · intro x y
    have hx := seed_range x
    have hy := seed_range y
    unfold RangeOK at hx hy
    unfold Par
    omega
  · intro x
    have hx := seed_range x
    unfold RangeOK at hx
    omega

theorem lift_regular {c : ι → Row} (hc : Regular c) (t : Row → Digit → Row)
    (ht : ∀ x i, (t x i).a % 2 = 1 ∧ (t x i).b % 2 = 1 ∧ (x.d ≠ 0 → (t x i).d ≠ 0))
    (hk : ∀ {x y i j}, Par x y → Key (t x i) (t y j) → i = j ∧ Key x y) :
    Regular (lift t c) := by
  constructor
  · rintro ⟨x,i⟩ ⟨y,j⟩
    exact ⟨(ht (c x) i).1.trans (ht (c y) j).1.symm,
      (ht (c x) i).2.1.trans (ht (c y) j).2.1.symm⟩
  · rintro ⟨x,i⟩
    exact (ht (c x) i).2.2 (hc.nz x)
  · rintro ⟨x,i⟩ ⟨y,j⟩ h
    obtain ⟨e,H⟩ := hk (i := i) (j := j) (hc.par x y) h
    exact Prod.ext (hc.unique x y H) e

theorem before_grow {c : ι → Row} (hc : Before c) : Before (lift grow c) := by
  refine ⟨lift_regular hc.1 _ ?_ grow_key, ?_⟩
  · intro x i
    cases i <;> simp only [grow] <;> omega
  · rintro ⟨x,i⟩ ⟨y,j⟩ h
    exact hc.2 x y (grow_forbidden (i := i) (j := j) (hc.1.par x y) h)

theorem before_turn {c : ι → Row} (hc : Before c) : After (lift turn c) := by
  refine ⟨lift_regular hc.1 _ ?_ turn_key, ?_⟩
  · intro x i
    cases i <;> simp only [turn] <;> omega
  · rintro ⟨x,i⟩ ⟨y,j⟩ h
    exact hc.2 x y (turn_forbidden (i := i) (j := j) (hc.1.par x y) h)

theorem after_hold {c : ι → Row} (hc : After c) : After (lift hold c) := by
  refine ⟨lift_regular hc.1 _ ?_ hold_key, ?_⟩
  · intro x i
    cases i <;> simp only [hold, grow] <;> omega
  · rintro ⟨x,i⟩ ⟨y,j⟩ h
    rcases hold_forbidden (i := i) (j := j) (hc.1.par x y) h with bad | ⟨he, hd⟩
    · exact hc.2 _ _ bad
    · have heq := hc.1.unique x y he
      subst y
      exact hc.1.nz x (by omega)

def Paths (α : Type) : ℕ → Type
  | 0 => α
  | n+1 => Paths α n × Digit

def start : (p : ℕ) → Paths Index p → Row
  | 0 => seed
  | p+1 => lift grow (start p)

abbrev Words (p q : ℕ) := Paths (Paths Index p × Digit) q

def code (p : ℕ) : (q : ℕ) → Words p q → Row
  | 0 => lift turn (start p)
  | q+1 => lift hold (code p q)

theorem starting (p : ℕ) : Before (start p) := by
  induction p with
  | zero => exact initial
  | succ p ih => exact before_grow ih

theorem separation (p q : ℕ) : After (code p q) := by
  induction q with
  | zero => exact before_turn (starting p)
  | succ q ih => exact after_hold ih

end TwoRows
