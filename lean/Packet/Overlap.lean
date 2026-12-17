import Packet.Marker

/-! The overlap construction. Inputs are the seed values a_0 and a
nontrivial-character coupling. The 8-bit marker and the separated
coupling magnitudes are furnished by the connection sets on paper. -/
namespace TwoRows
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

def opposite (f : Index → ℤ) : (r : ℕ) → Paths Index r → Row
  | 0, x => ⟨f x, -f x-1, 0⟩
  | r+1, x => grow (opposite f r x.1) x.2

theorem opp_parity (f : Index → ℤ) (r : ℕ) (x y : Paths Index r)
    (same : first r x=first r y) : Par (opposite f r x) (opposite f r y) := by
  cases r with
  | zero =>
    change x=y at same
    rw [same]
    exact ⟨rfl,rfl⟩
  | succ s =>
    change Paths Index s × Digit at x y
    obtain ⟨x,i⟩ := x
    obtain ⟨y,j⟩ := y
    cases i <;> cases j <;> simp only [Par,opposite,grow] <;> omega

theorem opp_descend (f : Index → ℤ) (r : ℕ) (x y : Paths Index r)
    (same : first r x=first r y) (ha : (opposite f r x).a=(opposite f r y).a)
    (hb : (opposite f r x).b=(opposite f r y).b) : x=y := by
  induction r with
  | zero => exact same
  | succ s ih =>
    change Paths Index s × Digit at x y
    obtain ⟨x,i⟩ := x
    obtain ⟨y,j⟩ := y
    have hh : first s x=first s y := same
    obtain ⟨pa,pb⟩ := opp_parity f s x y hh
    have r1 : i=j ∧ (opposite f s x).a=(opposite f s y).a ∧
        (opposite f s x).b=(opposite f s y).b := by
      cases i <;> cases j <;> simp only [opposite,grow] at ha hb <;> exact ⟨by first | rfl | omega, by omega, by omega⟩
    exact Prod.ext (ih _ _ hh r1.2.1 r1.2.2) r1.1

def digitIndex : Digit → ℤ
  | .pp => 0
  | .mp => 1
  | .pm => 2
  | .mm => 3

def tag8 (x : Index) (i : Digit) : ℤ := -511+4*(x.toNat:ℤ)+256*digitIndex i

theorem tag_decode {v w : ℤ} {x y : Index} {i j : Digit}
    (hx : v%1024=tag8 x i%1024) (hy : w%1024=tag8 y j%1024)
    (hv : |v|=|w|) : x=y ∧ i=j := by
  have h1 : x.toNat<64 := x.toFin.isLt
  have h2 : y.toNat<64 := y.toFin.isLt
  have e := abs_eq_abs.mp hv
  have h3 : 0≤digitIndex i ∧ digitIndex i≤3 := by cases i <;> decide
  have h4 : 0≤digitIndex j ∧ digitIndex j≤3 := by cases j <;> decide
  unfold tag8 at hx hy
  have hxy : x.toNat=y.toNat := by omega
  have hij : digitIndex i=digitIndex j := by omega
  exact ⟨BitVec.eq_of_toNat_eq hxy,by cases i <;> cases j <;> first | rfl | contradiction⟩

theorem opp_unpack {u w a b : ℤ} (hu : u%2=0) (ha : a%2=0)
    (hw : w%2=1) (hb : b%4=w%4)
    (t : |u+w|=|a+b|) (d : |w-u|=|b-a|) : u=a ∧ w=b := by
  have h := abs_eq_abs.mp t
  have k := abs_eq_abs.mp d
  omega

theorem opp_last (f : Index → ℤ) (p : ℕ) (x : Paths Index (p+1)) :
    (opposite f (p+1) x).a%2=1 ∧ (opposite f (p+1) x).b%2=1 := by
  change Paths Index p × Digit at x
  obtain ⟨x,i⟩ := x
  cases i <;> simp only [opposite,grow] <;> omega

theorem overlap_decode (f : Index → ℤ) (p : ℕ)
    (x y : Paths Index (p+1) × Digit) (s v w : ℤ) (hs : s%4=0)
    (vx : v%1024=tag8 (first (p+1) x.1) x.2%1024)
    (vy : w%1024=tag8 (first (p+1) y.1) y.2%1024)
    (hv : |v|=|w|) :
    let m := opposite f (p+2) x
    let n := opposite f (p+2) y
    |(m.a+beta x.2+s)+(m.b+s)|=|(n.a+beta y.2+s)+(n.b+s)| →
    disc ((m.b+s)-(m.a+beta x.2+s)) v =
      disc ((n.b+s)-(n.a+beta y.2+s)) w → x=y := by
  obtain ⟨x,i⟩ := x
  obtain ⟨y,j⟩ := y
  obtain ⟨hh,hj⟩ := tag_decode vx vy hv
  change i=j at hj
  subst j
  intro m n ht hd
  have eqv : v^2=w^2 := (sq_eq_sq_iff_abs_eq_abs v w).mpr hv
  unfold disc at hd
  rw [eqv] at hd
  have hdiff : |(m.b+s)-(m.a+beta i+s)|=|(n.b+s)-(n.a+beta i+s)| := by
    apply (sq_eq_sq_iff_abs_eq_abs _ _).mp
    exact add_right_cancel hd
  have hx := (opp_last f p x).2
  have hy := (opp_last f p y).2
  have ax : (m.a+beta i+s)%2=0 ∧ (n.a+beta i+s)%2=0 ∧ (m.b+s)%2=1 ∧
      (n.b+s)%4=(m.b+s)%4 := by
    have em : m = grow (opposite f (p+1) x) i := rfl
    have en : n = grow (opposite f (p+1) y) i := rfl
    rw [em,en]
    cases i <;> simp only [grow,beta] <;> omega
  obtain ⟨ac,bc⟩ := opp_unpack ax.1 ax.2.1 ax.2.2.1 ax.2.2.2 ht hdiff
  apply opp_descend f (p+2)
  · exact hh
  · change m.a=n.a
    omega
  · change m.b=n.b
    omega

end TwoRows
