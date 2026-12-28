import Std

/- Dujella 4.3. Adaptation of Natanael Wildner Fraga's argument in the variables (t,w) with t = x - 6w. -/
namespace Pell

def Pair (x y : Int) : Prop := ∃ z : Int, x * y + 1 = z^2

def Quad (a b c d : Int) : Prop :=
  0 < a ∧ a < b ∧ b < c ∧ c < d ∧
  Pair a b ∧ Pair a c ∧ Pair a d ∧ Pair b c ∧ Pair b d ∧ Pair c d

private theorem parameters (n : Nat) :
    ∃ w t b : Int, (n : Int) + 66 ≤ w ∧ w < t ∧ 2*t < 3*w ∧
      4*b = 9*w - 6*t ∧ t^2 + 12*t*w - 18*w^2 = 1 := by
  induction n with
  | zero => exact ⟨66, 89, 15, by decide⟩
  | succ n ih =>
    obtain ⟨w,t,b,h1,h2,h3,h4,h5⟩ := ih
    let W := 64020*t + 854569*w
    let T := 86329*t + 1152360*w
    refine ⟨W, T, (9*W - 6*T)/4, ?_, ?_, ?_, ?_, ?_⟩
    · unfold W; omega
    · unfold W T; omega
    · unfold W T; omega
    · unfold W T; omega
    · unfold W T; grind

private theorem lower {x y : Int} (h : 0 ≤ y) (k : 1 ≤ x) : y ≤ x*y := by
  simpa using Int.mul_le_mul_of_nonneg_right k h

private theorem first (a p r : Int) (h : a*p+1 = r^2)
    (ha : 0 < a) (hp : a < p) (hr : 2 ≤ r) :
    Quad a p (a+p+2*r) (4*r*(a+r)*(p+r)) ∧
    a*(4*r*(a+r)*(p+r))+1 = (2*r*(a+r)-1)^2 := by
  have H : (a+r)*(p+r) = r*(a+p+2*r)-1 := by grind
  have hq : a+p+2*r < 4*r*(a+r)*(p+r) := by
    have h1 := lower (show 0 ≤ a+p+2*r by omega) (show 1 ≤ r by omega)
    have h2 := lower (show 0 ≤ r*(a+p+2*r)-1 by omega) (show 1 ≤ r by omega)
    have h3 : 4*r*(a+r)*(p+r) = 4*(r*(r*(a+p+2*r)-1)) := by grind
    omega
  have had : a*(4*r*(a+r)*(p+r))+1 = (2*r*(a+r)-1)^2 := by grind
  exact ⟨⟨ha,hp,by omega,hq,⟨r,h⟩,⟨a+r,by grind⟩,⟨2*r*(a+r)-1,had⟩,
    ⟨p+r,by grind⟩,⟨2*r*(p+r)-1,by grind⟩,⟨2*(a+r)*(p+r)+1,by grind⟩⟩,had⟩

private theorem regular (a b e t X Y : Int)
    (hb : 0 < b) (ha : b < a) (he : a < e)
    (ht : 0 < t) (hx : 0 < X) (hy : 0 < Y)
    (hab : a*b+1 = t^2) (hae : a*e+1 = X^2) (hbe : b*e+1 = Y^2) :
    let d := a+b+(2*a*b+1)*e+2*t*X*Y
    Quad b a e d ∧ a*d+1 = (t*X+a*Y)^2 := by
  intro d
  have hd : e < d := by
    have h1 := Int.mul_pos (show 0 < 2*a by omega) hb
    have h2 := lower (show 0 ≤ e by omega) (show 1 ≤ 2*a*b+1 by omega)
    have h3 := Int.mul_pos (Int.mul_pos (show 0 < 2*t by omega) hx) hy
    unfold d; omega
  have had : a*d+1 = (t*X+a*Y)^2 := by unfold d; grind
  refine ⟨⟨hb,ha,he,hd,⟨t,by grind⟩,⟨Y,hbe⟩,⟨b*X+t*Y,?_⟩,
    ⟨X,hae⟩,⟨t*X+a*Y,had⟩,⟨t*e+X*Y,?_⟩⟩,had⟩ <;> unfold d <;> grind

private theorem coincide (a b t w : Int) (ha : a = 8*w) (hab : a*b+1 = t^2)
    (hp : t^2 + 12*t*w - 18*w^2 = 1) :
    let U := 4*t^2-1
    let V := t*(4*t^2-3)
    let r := 4*w*(4*t-3*w-1)-1
    t*(V+a*U)+a*(V+b*U) = 2*r*(a+r)-1 := by
  intro U V r
  have h : t*(V+a*U)+a*(V+b*U) = (t+a)*V+(a*t+(t^2-1))*U := by grind
  rw [h]
  have hid : (t+a)*V+(a*t+(t^2-1))*U - (2*r*(a+r)-1) =
      8*(t^2-4*t*w+2*w^2)*(t^2+12*t*w-18*w^2-1) := by
    unfold U V r; rw [ha]; grind
  rw [hp] at hid
  grind

private theorem second (a b t : Int) (hb : 0 < b) (ha : b < a)
    (ht : 2 ≤ t) (hab : a*b+1 = t^2) :
    let U := 4*t^2-1
    let V := t*(4*t^2-3)
    ∃ e d : Int, Quad b a e d ∧ a*d+1 = (t*(V+a*U)+a*(V+b*U))^2 := by
  intro U V
  let e := U*((a+b)*U+2*V)
  have hs : 2 ≤ t^2 := by
    have := lower (show 0 ≤ t by omega) (show 1 ≤ t by omega)
    have heq : t^2 = t*t := by grind
    omega
  have hu : 0 < U := by unfold U; omega
  have hv : 0 < V := Int.mul_pos (by omega) (by omega)
  have he : a < e := by
    have h1 := lower (show 0 ≤ a+b by omega) (show 1 ≤ U by omega)
    rw [Int.mul_comm] at h1
    have h2 := lower (show 0 ≤ (a+b)*U+2*V by omega) (show 1 ≤ U by omega)
    unfold e; omega
  have hx := Int.mul_pos (show 0 < a by omega) hu
  have hy := Int.mul_pos hb hu
  have hid : V^2-(t^2-1)*U^2=1 := by unfold U V; grind
  have hae : a*e+1 = (V+a*U)^2 := by unfold e; grind
  have hbe : b*e+1 = (V+b*U)^2 := by unfold e; grind
  exact ⟨e, _, regular a b e t (V+a*U) (V+b*U) hb ha he (by omega)
    (by omega) (by omega) hab hae hbe⟩

/-- For any bound there are two increasing quadruples with distinct least elements and a common maximum exceeding the bound. Hence there are infinitely many pairs. -/
theorem problem_4_3 (n : Nat) :
    ∃ a b p q e d : Int, (n : Int) < d ∧ b < a ∧ Quad a p q d ∧ Quad b a e d := by
  obtain ⟨w,t,b,hw,ht,hb,h4,hpell⟩ := parameters n
  let a := 8*w
  let l := 4*t-3*w-1
  let p := l*(2*w*l-1)
  let r := 4*w*l-1
  have hba : 0 < b ∧ b < a := by unfold a; omega
  have hl : 6 ≤ l := by unfold l; omega
  have hlw := Int.mul_le_mul_of_nonneg_left hl (show 0 ≤ 2*w by omega)
  have hlp := Int.mul_le_mul_of_nonneg_right hl (show 0 ≤ 2*w*l-1 by omega)
  have hp : a < p := by unfold a p; omega
  have hr : 2 ≤ r := by
    have h := Int.mul_le_mul_of_nonneg_left hl (show 0 ≤ 4*w by omega)
    unfold r; omega
  have hap : a*p+1 = r^2 := by unfold a p r; grind
  have hab : a*b+1 = t^2 := by unfold a; grind
  obtain ⟨hQ,hd⟩ := first a p r hap (by omega) hp hr
  obtain ⟨e,d,hR,hd'⟩ := second a b t hba.1 hba.2 (by omega) hab
  rw [coincide a b t w rfl hab hpell] at hd'
  have heq : d = 4*r*(a+r)*(p+r) := by
    apply Int.eq_of_mul_eq_mul_left (show a ≠ 0 by omega)
    change a*d+1 = (2*r*(a+r)-1)^2 at hd'
    omega
  refine ⟨a,b,p,a+p+2*r,e,d,?_,hba.2,heq.symm ▸ hQ,hR⟩
  have h1 := hR.2.2.1
  have h2 := hR.2.2.2.1
  unfold a at h1; omega

#print axioms problem_4_3
end Pell
