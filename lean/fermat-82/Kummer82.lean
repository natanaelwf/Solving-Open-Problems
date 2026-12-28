import Curve82
import Coords82
import Dyadic82

noncomputable section
namespace F82
open WeierstrassCurve.Affine
set_option maxHeartbeats 1600000

def P : Pt := pt (ns.mpr Pval)
def Q : Pt := pt (ns.mpr Qval)
def R : Pt := pt (ns.mpr Rval)
def T : Pt := pt (ns.mpr (by simp : (0:K)^2=0*(0-e)*(0-f)))
def U : Pt := pt (ns.mpr (by simp : (0:K)^2=e*(e-e)*(e-f)))

theorem killed {x : K} (h : E.Nonsingular x 0) : pt h + pt h = 0 :=
  Point.add_of_Y_eq rfl (by rw [negY_eq,neg_zero])
theorem killT : T+T=0 := killed _
theorem killU : U+U=0 := killed _

def der (t : K) := 3*t^2+2*D*t+B
def adj (d x : K) : K := if x=0 then d else x
def mu (t : K) : Pt → K
  | .zero => 1
  | .some x _ _ => adj (der t) (x-t)

lemma dz : der 0 = e*f := by simp [der,B]
lemma de : der e = e*(e-f) := by
  unfold der B
  rw [←neg_neg D,←ef];ring

lemma der_ne {t : K} (ht : t=0 ∨ t=e) : der t ≠ 0 := by
  rcases ht with rfl|rfl
  · rw [dz];exact mul_ne_zero e_ne f_ne
  · rw [de];exact mul_ne_zero e_ne ef_ne

lemma mu_ne {t : K} (ht : t=0 ∨ t=e) (Z : Pt) : mu t Z ≠ 0 := by
  cases Z
  · exact one_ne_zero
  · rw [mu,adj]
    split
    · exact der_ne ht
    · assumption

lemma same_chord {a b c d z m : K} (hd : d ≠ 0) (h : a*b*c=z^2)
    (g : a*b+a*c+b*c+2*m*z=d) : adj d a * adj d b * adj d c ≃₂ 1 := by
  have ha (w : K) : w=0 → adj d w = d := fun hw => ite_eq_left hw
  have hb (w : K) : w≠0 → adj d w = w := fun hw => ite_eq_right hw
  have hz (h' : a*b*c=0) : z=0 := eq_zero_of_pow_eq_zero (h.symm.trans h')
  by_cases h1 : a=0
  · rw [hz (by rw [h1];ring),h1] at g
    have hh : b*c=d := by simpa using g
    have hn : b*c ≠ 0 := hh ▸ hd
    rw [ha _ h1,hb _ (left_ne_zero_of_mul hn),hb _ (right_ne_zero_of_mul hn)]
    exact ⟨d,by rw [mul_assoc,hh];ring⟩
  by_cases h2 : b=0
  · rw [hz (by rw [h2];ring),h2] at g
    have hh : a*c=d := by simpa using g
    have hn : a*c ≠ 0 := hh ▸ hd
    rw [hb _ h1,ha _ h2,hb _ (right_ne_zero_of_mul hn)]
    exact ⟨d,by rw [mul_right_comm,hh];ring⟩
  by_cases h3 : c=0
  · rw [hz (by rw [h3];ring),h3] at g
    have hh : a*b=d := by simpa using g
    rw [hb _ h1,hb _ h2,ha _ h3,hh];exact ⟨d,by ring⟩
  rw [hb _ h1,hb _ h2,hb _ h3];exact ⟨z,by rw [h,one_mul]⟩

theorem mu_add {t : K} (ht : t=0 ∨ t=e) (A C : Pt) :
    mu t (A+C) ≃₂ mu t A * mu t C := by
  cases A with
  | zero => rw [←Point.zero_def,zero_add,show mu t 0 = 1 from rfl,one_mul];exact Same.refl _
  | some x y h =>
    cases C with
    | zero => rw [←Point.zero_def,add_zero,show mu t 0 = 1 from rfl,mul_one];exact Same.refl _
    | some u v g =>
      have hn := mul_ne_zero (mu_ne ht (pt h)) (mu_ne ht (pt g))
      apply Same.cancel _ hn
      by_cases ne : x=u ∧ y=E.negY u v
      · rw [Point.add_of_Y_eq ne.1 ne.2,show mu t 0 = 1 from rfl,one_mul]
        change adj _ (x-t) * adj _ (u-t) ≃₂ 1
        rw [ne.1];exact ⟨_,by rw [one_mul,sq]⟩
      rw [Point.add_some ne,mul_comm]
      let m := E.slope x u y v
      let X := E.addX x u m
      let z := y-m*(x-t)
      have hm : x*u+x*X+u*X+2*m*(y-m*x)=B := (chord h g ne).1
      have he : (x-t)*(u-t)+(x-t)*(X-t)+(u-t)*(X-t)+2*m*z=der t := by
        unfold X z der;unfold X at hm;rw [x_add] at hm ⊢
        linear_combination hm
      have hr : t^3+D*t^2+B*t=0 := by
        rcases ht with rfl|rfl
        · ring
        · rw [←neg_neg D,←ef,B];ring
      have hh : (x-t)*(u-t)*(X-t)=z^2 := by
        unfold X z;unfold X at hm;rw [x_add] at hm ⊢
        linear_combination (x-t)*hm - eqC h - hr
      exact same_chord (der_ne ht) hh he

theorem plain {x y : K} (h : E.Nonsingular x y) (hy : y ≠ 0) :
    mu 0 (pt h) = x ∧ mu e (pt h) = x-e := by
  have hn : x*(x-e)*(x-f) ≠ 0 := (ns.mp h) ▸ pow_ne_zero _ hy
  have hl := left_ne_zero_of_mul hn
  simp only [mu,true_and,adj,sub_zero,ite_eq_right (left_ne_zero_of_mul hl),ite_eq_right (right_ne_zero_of_mul hl)]
lemma pq1 : mu 0 (P+Q) ≃₂ inc gam := by
  apply (mu_add (Or.inl rfl) P Q).trans
  rw [P,Q,(plain _ neP).1,(plain _ neQ).1];exact Pgam
lemma pq2 : mu e (P+Q) ≃₂ eta*inc a2 := by
  apply (mu_add (Or.inr rfl) P Q).trans
  rw [P,Q,(plain _ neP).2,(plain _ neQ).2];exact PH
end F82
