import Packet.Bounds

/-! From integer codes to unordered-root invariants, including the
exceptional trivial character. p = k - 1 and q + 1 = r - k. -/
namespace TwoRows

def stamp (x : Row) (i : Digit) (c : ℤ) : ℤ × ℤ :=
  (|2*(x.a+c) + (x.d+beta i)|, disc (x.d+beta i) (x.b+c))

set_option maxHeartbeats 1200000

theorem common_part {x y : Row} {i j : Digit}
    (ax : x.a%2=1) (ay : y.a%2=1)
    (dx : x.d%4=y.d%4) (de : x.d%2=0)
    (bx : x.b%4=(2+beta i)%4) (by' : y.b%4=(2+beta j)%4)
    (ht : |2*x.a+(x.d+beta i)|=|2*y.a+(y.d+beta j)|)
    (hg : |x.d+beta i|=|y.d+beta j|) (hv : |x.b|=|y.b|) :
    Key x y ∨ W x y := by
  have hi : beta i=1 ∨ beta i= -1 := by cases i <;> decide
  have hj : beta j=1 ∨ beta j= -1 := by cases j <;> decide
  have h1 := abs_eq_abs.mp hg
  have h2 := abs_eq_abs.mp hv
  rcases abs_eq_abs.mp ht with e|e
  · have h3 : x.d+beta i = y.d+beta j := by omega
    have h4 : beta i = beta j := by omega
    have h5 : x.b=y.b := by omega
    exact Or.inl ⟨by omega, h5, Or.inl (by omega)⟩
  · have h3 : x.d+beta i = -(y.d+beta j) := by omega
    have h4 : beta i = -beta j := by omega
    have h5 : x.b= -y.b := by omega
    exact Or.inr ⟨by omega, h5, by omega⟩

theorem super_bound {m t u : ℤ} (b : Bs m t) (e : Bs m u) (hm : 1 ≤ m) :
    7*m ≤ |t+32*m^2| ∧ |u| < 7*m := by
  have v := b.2
  have hv : -t ≤ 7*m-1 := (neg_le_abs t).trans v
  refine ⟨?_, by have := e.2; omega⟩
  apply le_trans _ (le_abs_self _)
  nlinarith [sq_nonneg (m-1)]

noncomputable def blockSig (p q : ℕ) (zero x : Words p (q+1)) : ℤ × ℤ := by
  classical
  exact stamp (code p (q+1) x) x.2 (if x = zero then 32*(L p (q+1))^2 else 0)

set_option maxHeartbeats 1200000

theorem signature_injective (p q : ℕ) (zero : Words p (q+1))
    (size : 8*H p ^ 2 ≤ L p (q+1)) : Function.Injective (blockSig p q zero) := by
  classical
  intro x y hs
  have htwo : 2 ≤ H p := by
    unfold H
    have a : (0:ℤ)<2^p := pow_pos (by decide) _
    omega
  have hm : 1 ≤ L p (q+1) := by nlinarith [sq_nonneg (H p-1)]
  have ee : H p % 2 = 0 := by unfold H; omega
  obtain ⟨vx,dx,ax,_⟩ := code_bounds p (q+1) x
  obtain ⟨vy,dy,ay,_⟩ := code_bounds p (q+1) y
  obtain ⟨ox,_,bx,gx⟩ := last_digit p q x.1 x.2
  obtain ⟨oy,_,by',gy⟩ := last_digit p q y.1 y.2
  let m := L p (q+1)
  let u := code p (q+1) x
  let w := code p (q+1) y
  let l := if x = zero then 32*m^2 else 0
  let r := if y = zero then 32*m^2 else 0
  change stamp u x.2 l = stamp w y.2 r at hs
  obtain ⟨ht,hd⟩ := Prod.mk.inj hs
  have ex : 8*H p^2+1 ≤ |u.b+l| := by
    dsimp only [l]
    split
    · have hi : 7*m ≤ |u.b + 32*m^2| := (super_bound vx vx hm).1
      dsimp [m] at hi ⊢
      omega
    · rw [add_zero]
      exact le_trans (add_le_add_right size 1) vx.1
  have ey : 8*H p^2+1 ≤ |w.b+r| := by
    dsimp only [r]
    split
    · have hi : 7*m ≤ |w.b + 32*m^2| := (super_bound vy vy hm).1
      dsimp [m] at hi ⊢
      omega
    · rw [add_zero]
      exact le_trans (add_le_add_right size 1) vy.1
  have px : (u.b+l)%2=1 := by
    have hu : u.b%2=1 := (code_bounds p (q+1) x).2.2.2
    unfold l
    split <;> omega
  have py : (w.b+r)%2=1 := by
    have hw : w.b%2=1 := (code_bounds p (q+1) y).2.2.2
    unfold r
    split <;> omega
  obtain ⟨ev,ed⟩ := gap htwo ex ey px py gx gy hd
  change |2*(u.a+l)+(u.d+beta x.2)|=|2*(w.a+r)+(w.d+beta y.2)| at ht
  change |u.d+beta x.2|=|w.d+beta y.2| at ed
  by_cases tx : x = zero
  · by_cases ty : y = zero
    · exact tx.trans ty.symm
    · have h1 : 7*m ≤ |u.b+32*m^2| := (super_bound vx vy hm).1
      have h2 : |w.b| < 7*m := (super_bound vx vy hm).2
      simp only [l,r,if_pos tx,if_neg ty,add_zero] at ev
      exact False.elim ((ne_of_lt (lt_of_lt_of_le h2 h1)) ev.symm)
  · by_cases ty : y = zero
    · have h1 : 7*m ≤ |w.b+32*m^2| := (super_bound vy vx hm).1
      have h2 : |u.b| < 7*m := (super_bound vy vx hm).2
      simp only [l,r,if_neg tx,if_pos ty,add_zero] at ev
      exact False.elim ((ne_of_lt (lt_of_lt_of_le h2 h1)) ev)
    · simp only [l,r,if_neg tx,if_neg ty,add_zero] at ev ht
      have dxy : u.d%4=w.d%4 := dx.2.2.trans dy.2.2.symm
      have du : u.d%2=0 := by have h : u.d%4=H p%4 := dx.2.2; omega
      rcases common_part ax ay dxy du bx by' ht ed ev with good | bad
      · exact (separation p (q+1)).1.unique x y good
      · exact ((separation p (q+1)).2 x y bad).elim

end TwoRows
