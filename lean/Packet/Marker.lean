import Packet.Residue

/-! The second injectivity argument. The input function is the final
difference, with the bounded error and residue supplied by the offset
construction. The conclusion is over all word lengths in this range. -/
namespace TwoRows

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

def first {α : Type} : (s : ℕ) → Paths α s → α
  | 0, x => x
  | s+1, x => first s x.1

def seedD (p q : ℕ) (x : Words p q) : ℤ :=
  (seed (first p (first q x).1)).d

theorem first_abs (p : ℕ) (x : Paths Index p) :
    |(start p x).d| = 2^p*|(seed (first p x)).d| := by
  induction p with
  | zero => simp [start, first]
  | succ p ih =>
    change Paths Index p × Digit at x
    obtain ⟨x,t⟩ := x
    rw [pow_succ', mul_assoc]
    simp only [first, ← ih x]
    cases t <;> simp [start,lift,grow,abs_mul]

theorem seed_abs (p q : ℕ) (x : Words p q) :
    |(code p q x).d| = H p * |seedD p q x| := by
  induction q with
  | zero =>
    change Paths Index p × Digit at x
    obtain ⟨x,t⟩ := x
    simp only [H,seedD,first,mul_assoc,←first_abs p x]
    cases t <;> simp [code,lift,turn,abs_mul]
  | succ q ih =>
    change Words p q × Digit at x
    obtain ⟨x,t⟩ := x
    exact ih x

theorem seed_interval (p q : ℕ) (x : Words p q) :
    -11≤seedD p q x ∧ seedD p q x≤11 ∧ seedD p q x%2=1 := by
  unfold seedD
  have hi := seed_range (first p (first q x).1)
  unfold RangeOK at hi
  omega

theorem marked_part {x y : Row} {i j : Digit} {d e : ℤ}
    (ax : x.a%2=1) (ay : y.a%2=1)
    (bx : x.b%4=(2+beta i)%4) (by' : y.b%4=(2+beta j)%4)
    (rx : d%4=(-beta i)%4) (ry : e%4=(-beta j)%4)
    (ex : |d-x.d|≤budget) (ey : |e-y.d|≤budget)
    (large : 4194304 ≤ |x.d|) (same : |x.d|=|y.d|)
    (ht : |2*x.a+d|=|2*y.a+e|)
    (hg : |d|=|e|) (hv : |x.b|=|y.b|) :
    Key x y ∨ W x y := by
  have hi : beta i=1 ∨ beta i= -1 := by cases i <;> decide
  have hj : beta j=1 ∨ beta j= -1 := by cases j <;> decide
  have h1 := abs_eq_abs.mp hg
  have h2 := abs_eq_abs.mp hv
  have h3 := abs_eq_abs.mp same
  rcases abs_eq_abs.mp ht with ht'|ht'
  · have hr : d=e := by omega
    have h4 : beta i=beta j := by omega
    exact Or.inl ⟨by omega,by omega,h3⟩
  · have hr : d= -e := by omega
    have h4 : beta i= -beta j := by omega
    have hd : x.d= -y.d := by
      unfold budget at ex ey
      simp only [abs_eq_max_neg] at ex ey large
      omega
    exact Or.inr ⟨by omega,by omega,hd⟩

noncomputable def offset (p q : ℕ) (zero x : Words p q) : ℤ := by
  classical
  exact if x=zero then 32*(L p q)^2 else 0

noncomputable def markedSig (p q : ℕ) (zero : Words p q)
    (δ : Words p q → ℤ) (x : Words p q) : ℤ × ℤ :=
  (|2*((code p q x).a+offset p q zero x)+δ x|,
    disc (δ x) ((code p q x).b+offset p q zero x))

theorem offset_bounds (p q : ℕ) (zero x : Words p q)
    (hm : 1 ≤ L p q) :
    L p q+1≤|(code p q x).b+offset p q zero x| ∧
    ((code p q x).b+offset p q zero x)%2=1 := by
  classical
  obtain ⟨vx,_,_,px⟩ := code_bounds p q x
  unfold offset
  split
  · have hi := (super_bound vx vx hm).1
    omega
  · simp only [add_zero]
    exact ⟨vx.1,px⟩

theorem marked_injective (p q : ℕ) (zero : Words p (q+1))
    (δ : Words p (q+1) → ℤ)
    (hh : 4194304 ≤ H p) (size : 4194304*H p ≤ L p (q+1))
    (near : ∀ x, |δ x-(code p (q+1) x).d| ≤ budget)
    (mark : ∀ x, Mark ((code p (q+1) x).b+offset p (q+1) zero x)
      (seedD p (q+1) x) (beta x.2) (δ x)) :
    Function.Injective (markedSig p (q+1) zero δ) := by
  classical
  intro x y hs
  have hm : 1 ≤ L p (q+1) := by omega
  obtain ⟨vx,dx,ax,_⟩ := code_bounds p (q+1) x
  obtain ⟨vy,_,ay,_⟩ := code_bounds p (q+1) y
  obtain ⟨_,ox,bx,_⟩ := last_digit p q x.1 x.2
  obtain ⟨_,oy,by',_⟩ := last_digit p q y.1 y.2
  obtain ⟨ex,px⟩ := offset_bounds p (q+1) zero x hm
  obtain ⟨ey,py⟩ := offset_bounds p (q+1) zero y hm
  have sx := seed_interval p (q+1) x
  have sy := seed_interval p (q+1) y
  obtain ⟨mx,rx⟩ := residue ox px sx.2.2 (mark x)
  obtain ⟨my,ry⟩ := residue oy py sy.2.2 (mark y)
  unfold markedSig at hs
  obtain ⟨ht,hd⟩ := Prod.mk.inj hs
  have mj := recover_seed sx sy (mx.symm.trans ((congrArg (fun z => z%128) hd).trans my))
  have same : |(code p (q+1) x).d|=|(code p (q+1) y).d| := by
    rw [seed_abs,seed_abs,mj]
  obtain ⟨ev,ed⟩ := marked_gap hh (le_trans (add_le_add_right size 1) ex)
    (le_trans (add_le_add_right size 1) ey) px py ⟨dx.1,dx.2.1⟩ same
    (near x) (near y) hd
  by_cases tx : x = zero
  · by_cases ty : y = zero
    · exact tx.trans ty.symm
    · have h1 := (super_bound vx vy hm).1
      have h2 := (super_bound vx vy hm).2
      simp only [offset,if_pos tx,if_neg ty,add_zero] at ev
      exact False.elim ((ne_of_lt (lt_of_lt_of_le h2 h1)) ev.symm)
  · by_cases ty : y = zero
    · have h1 := (super_bound vy vx hm).1
      have h2 := (super_bound vy vx hm).2
      simp only [offset,if_neg tx,if_pos ty,add_zero] at ev
      exact False.elim ((ne_of_lt (lt_of_lt_of_le h2 h1)) ev)
    · simp only [offset,if_neg tx,if_neg ty,add_zero] at ev ht
      rcases marked_part ax ay bx by' rx ry (near x) (near y) (le_trans hh dx.1)
        same ht ed ev with good | bad
      · exact (separation p (q+1)).1.unique x y good
      · exact ((separation p (q+1)).2 x y bad).elim

theorem mark_from_tail {v j b D T e : ℤ} (hv : v%16=T%16)
    (hb : b=1 ∨ b= -1) (hd : D%64=0)
    (he : e%64=(b*(2*T^2-1-2*j))%64) : Mark v j b (D+e) := by
  have h := keep_square hv
  unfold Mark
  rcases hb with h'|h' <;> rw [h'] at he ⊢ <;> omega

theorem tail_injective (p q : ℕ) (zero : Words p (q+1))
    (T e : Words p (q+1) → ℤ)
    (hh : 4194304 ≤ H p) (size : 4194304*H p ≤ L p (q+1))
    (h64 : H p % 64=0)
    (tail : ∀ x, (code p (q+1) x).b%16=T x%16)
    (small : ∀ x, |e x|≤budget)
    (digit : ∀ x, e x%64=(beta x.2*(2*(T x)^2-1-2*seedD p (q+1) x))%64) :
    Function.Injective (markedSig p (q+1) zero
      (fun x => (code p (q+1) x).d+e x)) := by
  classical
  apply marked_injective p q zero _ hh size
  · intro x
    simpa only [add_sub_cancel_left] using small x
  · intro x
    have tv : ((code p (q+1) x).b+offset p (q+1) zero x)%16=T x%16 := by
      have := tail x
      unfold offset
      split <;> omega
    have hd : (code p (q+1) x).d %64=0 := by
      have h1 := seed_abs p (q+1) x
      obtain ⟨k,hk⟩ : ∃ k : ℤ, H p=64*k := ⟨H p/64,by omega⟩
      rw [hk,mul_assoc,abs_eq_max_neg] at h1
      omega
    exact mark_from_tail tv (last_digit p q x.1 x.2).2.1 hd (digit x)

end TwoRows
