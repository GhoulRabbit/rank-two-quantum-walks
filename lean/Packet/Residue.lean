import Packet.Signature

/-! Decoding a seed coefficient and separating discriminants in the
bounded-offset construction. The residue hypothesis uses the actual
coupling v. It is unchanged by replacing v by a representative mod 16. -/
namespace TwoRows

set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

def budget : ℤ := (256+63)*63^2

theorem keep_square {v w : ℤ} (hw : v%16=w%16) : v^2%32=w^2%32 := by
  obtain ⟨a,ha⟩ : ∃ a : ℤ, v=w+16*a := ⟨(v-w)/16,by omega⟩
  have : v^2=w^2+32*(a*w+8*a^2) := by rw [ha]; ring
  omega

theorem odd_sq {v : ℤ} (hv : v%2=1) : v^2%8=1 := by
  obtain ⟨a,ha⟩ : ∃ a : ℤ, v=4*a+1 ∨ v=4*a+3 := ⟨v/4,by omega⟩
  rcases ha with h|h
  · have : v^2=1+8*(2*a^2+a) := by rw [h]; ring
    omega
  · have : v^2=1+8*(2*a^2+3*a+1) := by rw [h]; ring
    omega

def Mark (v j b δ : ℤ) : Prop := δ%64=(b*(2*v^2-1-2*j))%64

theorem residue {v j b δ : ℤ} (hb : b=1 ∨ b= -1)
    (hv : v%2=1) (hj : j%2=1) (he : Mark v j b δ) :
    disc δ v %128=((1-2*j)^2+4)%128 ∧ δ%4=(-b)%4 := by
  unfold Mark at he
  have w := odd_sq hv
  obtain ⟨t,ht⟩ : ∃ t : ℤ, v^2=1+8*t := ⟨v^2/8, by omega⟩
  obtain ⟨a,ha⟩ : ∃ a : ℤ, j=1+2*a := ⟨j/2, by omega⟩
  obtain ⟨z,hz⟩ : ∃ z : ℤ, δ=b*(2*v^2-1-2*j)+64*z :=
    ⟨(δ-b*(2*v^2-1-2*j))/64, by omega⟩
  have e : disc δ v = (1-2*j)^2+4 +
      128*(-a*t+2*t^2+b*(1-2*j+16*t)*z+32*z^2) := by
    unfold disc
    rw [hz,ht,ha]
    rcases hb with h|h <;> rw [h] <;> ring
  refine ⟨by omega,?_⟩
  rcases hb with h|h <;> rw [h] at hz ⊢ <;> omega

theorem recover_seed {i j : ℤ} (hi : -11≤i ∧ i≤11 ∧ i%2=1)
    (hj : -11≤j ∧ j≤11 ∧ j%2=1)
    (eq : ((1-2*i)^2+4)%128=((1-2*j)^2+4)%128) : i=j := by
  let tag := fun n : Fin 12 => ((1-2*(2*(n.val:ℤ)-11))^2+4)%128
  have ht : ∀ x y : Fin 12, tag x=tag y → x=y := by unfold tag; decide +kernel
  let x : Fin 12 := ⟨((i+11)/2).toNat,by omega⟩
  let y : Fin 12 := ⟨((j+11)/2).toNat,by omega⟩
  have hx : 2*(x.val:ℤ)-11=i := by dsimp [x]; omega
  have hy : 2*(y.val:ℤ)-11=j := by dsimp [y]; omega
  have he : x=y := ht _ _ (by dsimp [tag]; rw [hx, hy]; exact eq)
  rw [he] at hx
  omega

theorem bound_square {h d e : ℤ} (hh : 4194304≤h)
    (hd : h≤|d| ∧ |d|≤11*h) (he : |e-d|≤budget) :
    (|d|-budget)^2≤e^2 ∧ e^2≤(|d|+budget)^2 := by
  have vb : budget = 1266111 := by decide
  have le : |d|-budget ≤ |e| := by
    simp only [abs_eq_max_neg] at he ⊢
    omega
  have ge : |e| ≤ |d|+budget := by
    simp only [abs_eq_max_neg] at he ⊢
    omega
  have lo := pow_le_pow_left₀ (by omega : 0 ≤ |d|-budget) le 2
  have up := pow_le_pow_left₀ (abs_nonneg e) ge 2
  rw [sq_abs] at up lo
  exact ⟨lo, up⟩

theorem marked_gap {h v w a b d e : ℤ} (hh : 4194304 ≤ h)
    (hv : 4194304*h+1 ≤ |v|) (hw : 4194304*h+1 ≤ |w|)
    (pv : v%2=1) (pw : w%2=1) (ha : h≤|a| ∧ |a|≤11*h)
    (hb : |a|=|b|) (hd : |d-a|≤budget) (he : |e-b|≤budget)
    (hde : disc d v=disc e w) : |v|=|w| ∧ |d|=|e| := by
  obtain ⟨l1,u1⟩ := bound_square hh ha hd
  obtain ⟨l2,u2⟩ := bound_square hh (show h≤|b| ∧ |b|≤11*h by omega) he
  rw [← hb] at l2 u2
  have m1 : d^2-e^2 < 16*(4194304*h) := by
    have := ha.2
    unfold budget at u1 l2
    nlinarith
  have m2 : e^2-d^2 < 16*(4194304*h) := by
    have := ha.2
    unfold budget at u2 l1
    nlinarith
  have eq : d^2+4*|v|^2=e^2+4*|w|^2 := by rw [sq_abs,sq_abs]; exact hde
  have ev : |v|=|w| := by
    have ov : |v|%2=1 := by rw [abs_eq_max_neg]; omega
    have ow : |w|%2=1 := by rw [abs_eq_max_neg]; omega
    rcases lt_trichotomy |v| |w| with lt|ee|gt
    · have := pow_le_pow_left₀ (by omega : 0≤|v|+2) (by omega : |v|+2≤|w|) 2
      nlinarith
    · exact ee
    · have := pow_le_pow_left₀ (by omega : 0≤|w|+2) (by omega : |w|+2≤|v|) 2
      nlinarith
  rw [ev] at eq
  exact ⟨ev,(sq_eq_sq_iff_abs_eq_abs d e).mp (by linarith)⟩
end TwoRows
