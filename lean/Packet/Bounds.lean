import Packet.Gap

namespace TwoRows

def beta : Digit → ℤ
  | .pp | .mp => 1
  | .pm | .mm => -1

def Bs (L v : ℤ) : Prop := L+1 ≤ |v| ∧ |v| ≤ 7*L-1
def Ds (H d : ℤ) : Prop := H ≤ |d| ∧ |d| ≤ 11*H ∧ d%4=H%4

theorem Bs_double {L v : ℤ} (h : Bs L v) {w : ℤ}
    (hw : w=2*v+1 ∨ w=2*v-1 ∨ w= -2*v+1 ∨ w= -2*v-1) : Bs (2*L) w := by
  simp only [Bs, abs_eq_max_neg] at h ⊢
  omega

theorem start_bounds (p : ℕ) (x : Paths Index p) :
    Bs (2^p) (start p x).b ∧ 2^p ≤ |(start p x).d| ∧
    |(start p x).d| ≤ 11*2^p ∧ (start p x).d % 2 = 2^p % (2:ℤ) := by
  induction p with
  | zero =>
    change Index at x
    have h := seed_range x
    simp only [start, Bs, abs_eq_max_neg, pow_zero]
    unfold RangeOK at h
    omega
  | succ p ih =>
    change Paths Index p × Digit at x
    obtain ⟨i,j⟩ := x
    obtain ⟨hb,hd,he,hm⟩ := ih i
    rw [pow_succ']
    constructor
    · apply Bs_double hb
      cases j <;> simp [start, lift, grow]
    · simp only [abs_eq_max_neg] at hd he
      cases j <;> simp only [start, lift, grow, abs_eq_max_neg] <;> omega

def H (p : ℕ) : ℤ := 2 * 2^p
def L (p q : ℕ) : ℤ := 2^q * H p

theorem code_bounds (p q : ℕ) (x : Words p q) :
    Bs (L p q) (code p q x).b ∧ Ds (H p) (code p q x).d ∧
    (code p q x).a % 2 = 1 ∧ (code p q x).b % 2 = 1 := by
  induction q with
  | zero =>
    change Paths Index p × Digit at x
    obtain ⟨i,j⟩ := x
    obtain ⟨hb,hd,he,hm⟩ := start_bounds p i
    simp only [L,H,pow_zero,one_mul]
    constructor
    · apply Bs_double hb
      cases j <;> simp [code, lift, turn]
    · simp only [abs_eq_max_neg] at hd he
      cases j <;> simp only [code, lift, turn, Ds, abs_eq_max_neg] <;> omega
  | succ q ih =>
    change Words p q × Digit at x
    obtain ⟨i,j⟩ := x
    obtain ⟨hb,hd,_,_⟩ := ih i
    have eq : L p (q+1) = 2 * L p q := by rw [L,L,pow_succ',mul_assoc]
    rw [eq]
    constructor
    · apply Bs_double hb
      cases j <;> simp [code, lift, hold, grow]
    · refine ⟨hd,?_⟩
      cases j <;> simp only [code,lift,hold,grow] <;> omega

theorem last_digit (p q : ℕ) (x : Words p q) (i : Digit) :
    beta i % 2 = 1 ∧ (beta i = 1 ∨ beta i = -1) ∧
    (code p (q+1) (x,i)).b % 4 = (2 + beta i) % 4 ∧
    deltaOK (H p) ((code p (q+1) (x,i)).d + beta i) := by
  obtain ⟨_,hd,_,hb⟩ := code_bounds p q x
  have hx : |beta i| = 1 := by cases i <;> simp [beta]
  have hp : |(code p q x).d + beta i| ≤ |(code p q x).d| + 1 := by
    simpa only [hx] using abs_add_le (code p q x).d (beta i)
  have hn : |(code p q x).d| ≤ |(code p q x).d + beta i| + 1 := by
    simpa only [add_sub_cancel_right, hx] using abs_sub ((code p q x).d + beta i) (beta i)
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases i <;> decide
  · cases i <;> decide
  · cases i <;> simp only [code,lift,hold,grow,beta] <;> omega
  · change deltaOK (H p) ((code p q x).d + beta i)
    unfold Ds at hd
    unfold deltaOK
    omega

end TwoRows
