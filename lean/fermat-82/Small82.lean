import Chart82
import Double82

noncomputable section
namespace F82
open WeierstrassCurve.Affine
set_option maxHeartbeats 400000
attribute [local irreducible] Deep LocalU d2 D B E
variable {i : Bool} {n : ℕ} {x y : K}

lemma small_from_inv (hn : 0<n) (h : E.Nonsingular x y) (hx : x ≠ 0)
    (hinv : Deep i (2*n) (1/x)) : Small i n (pt h) := by
  let z := 1+(D*(1/x)+B*(1/x)^2)
  have hu : LocalU i z := ((hinv.left (deepD i)).add
    (((hinv.pow 2).left (deepB i)).weaken (k:=2*n) (by omega))).oneAdd (by omega)
  have he : y^2 = x^3*z := by rw [eqC h];unfold z;field_simp;ring
  have hy : y ≠ 0 := fun e => mul_ne_zero (pow_ne_zero 3 hx) hu.ne (by rw [←he,e];ring)
  have ht : Deep i n (tc x y) := by
    apply Deep.sqrt
    rw [show tc x y^2=(1/x)/z by unfold tc;rw [div_pow,neg_sq,he];have := hu.ne;field_simp]
    exact hinv.divU hu
  have hw : Deep i (3*n) (wc y) := by
    rw [show wc y=tc x y*(1/x) by unfold wc tc;field_simp]
    exact (ht.mul hinv).weaken (by omega)
  exact ⟨hy,ht,hw⟩

lemma small1 {x y : K} (h : E.Nonsingular x y) (hx : x ≠ 0 ∧ Deep i 2 (1/x)) : Small i 1 (pt h) := by
  apply small_from_inv (n:=1) (by decide) h hx.1
  rw [mul_one];exact hx.2

lemma small_two (i : Bool) (A : Pt) : Small i 1 (A+A) := by
  cases A with
  | zero => rw [←Point.zero_def,zero_add];exact small_zero ..
  | some x y h =>
    by_cases hy : y = 0
    · subst y;rw [Point.add_self_of_Y_eq (show (0:K) = E.negY x 0 by rw [negY_eq,neg_zero])]
      exact small_zero ..
    rw [Point.add_self_of_Y_ne (nY x hy)]
    exact small1 (x:=E.addX x x (E.slope x x y y)) _ (inv_dup i h hy)

def mult (k : ℕ) (P : Pt) := (2^k:ℕ) • P
lemma mult0 (P : Pt) : mult 0 P = P := by simp [mult]
lemma multSuc (k : ℕ) (P : Pt) : mult (k+1) P = mult k P + mult k P := by
  rw [mult,mult,pow_succ',mul_smul,two_smul]
lemma mult_add (n : ℕ) (A Z : Pt) : mult n (A+Z) = mult n A+mult n Z := by unfold mult;exact nsmul_add A Z (2^n)
lemma mult_neg (n : ℕ) (A : Pt) : mult n (-A) = -mult n A := by simp [mult]
lemma mult_kill (hn : 0<n) {A : Pt} (h : A+A=0) : mult n A=0 := by
  cases n with
  | zero => omega
  | succ k => rw [multSuc,←mult_add,h];simp [mult]

lemma small_mult (i : Bool) (A : Pt) (hn : 0<n) : Small i n (mult n A) := by
  induction n with
  | zero => omega
  | succ k ih =>
    rw [multSuc]
    by_cases hk : k=0
    · rw [hk,mult0];exact small_two ..
    exact (ih (by omega)).twice (by omega)

end F82
