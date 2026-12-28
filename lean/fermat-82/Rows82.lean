import Small82
import Functional82
import ModTwo82

noncomputable section
namespace F82
open WeierstrassCurve.Affine
set_option maxHeartbeats 450000
attribute [local irreducible] tc wc Deep LocalU d2 D B E

variable {i : Bool} {k n : ℕ} {A C : Pt}

def rn (n : ℕ) (A : Pt) := tt (mult n A)/2^n
def row (n : ℕ) (A : Pt) : V2 := fun i => integralPart i (rn n A)

lemma rn_int (i : Bool) (A : Pt) (hn : 0<n) : Deep i 0 (rn n A) :=
  ((small_mult i A hn).dep.scale (k:=n) le_rfl).int
lemma row_spec (i : Bool) (A : Pt) (hn : 0<n) : d2 i (rn n A) = j2 (row n A i) :=
  part_spec (rn_int i A hn)

lemma rn_add (i : Bool) (hn : 0<n) (A C : Pt) :
    Deep i (2*n) (rn n (A+C)-(rn n A + rn n C)) := by
  have h := (small_add hn (small_mult i A hn) (small_mult i C hn)).2
  rw [rn,rn,rn,mult_add,←add_div,←sub_div]
  exact (h.scale (k:=n) (by omega)).weaken (by omega)
lemma row_add (i : Bool) (hn : 0<n) (A C : Pt) :
    (2:O2)^(2*n) ∣ row n (A+C) i - (row n A i + row n C i) :=
  part_diff' (row_spec i _ hn) (repr_add (row_spec i _ hn) (row_spec i _ hn))
    (rn_add i hn A C)

lemma rn_succ {a : ℕ} (hn : 0<a+n) (h : Small i (a+n) (mult n A)) :
    Deep i (3*a+2*n-1) (rn (n+1) A - rn n A) := by
  have hh := (small_add hn h h).2
  rw [rn,rn,multSuc]
  rw [show ∀ t z : K, z/2^(n+1)-t/2^n=(z-(t+t))/2^(n+1) by
    intro t z;rw [pow_succ];field_simp;ring]
  exact (hh.scale (k:=n+1) (by omega)).weaken (by omega)

lemma stable (i : Bool) (A : Pt) (hn : 4 ≤ n) :
    (2:O2)^7 ∣ row n A i - row 4 A i := by
  induction n,hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have h := rn_succ (i:=i) (n:=n) (a:=0) (A:=A) (by omega)
      (by rw [zero_add];exact small_mult i A (by omega))
    have hd := part_diff' (row_spec i A (show 0<n+1 by omega)) (row_spec i A (show 0<n by omega))
      (h.weaken (k:=7) (by omega))
    simpa only [sub_add_sub_cancel] using dvd_add hd ih

lemma ttneg (A : Pt) : tt (-A) = -tt A := by
  cases A with
  | zero => rw [←Point.zero_def,neg_zero,show tt 0=0 from rfl,neg_zero]
  | some x y h =>
    rw [Point.neg_some,tt,tt,negY_eq]
    unfold tc;rw [div_neg]
lemma row_neg (hn : 0<n) (A : Pt) : row n (-A) = -row n A := by
  funext i
  apply part_eq
  rw [show rn n (-A) = -rn n A by rw [rn,rn,mult_neg,ttneg,neg_div],
    map_neg,row_spec i A hn,Pi.neg_apply,map_neg]

lemma row_kill (hn : 0<n) (h : A+A=0) : row n A = 0 := by
  funext i
  rw [row,rn,mult_kill hn h,show tt 0=0 from rfl,zero_div,part_zero];rfl

end F82
