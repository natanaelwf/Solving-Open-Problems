import Annihilate82

noncomputable section
namespace F82
open QuadraticAlgebra
set_option maxHeartbeats 500000
attribute [local irreducible] tc wc Deep LocalU d2 D B E

variable {A : Pt} {i : Bool} {a n : ℕ}

def Close (i : Bool) (a : ℕ) (A : Pt) (d : Z2) : Prop :=
  Small i a A ∧ ∃ t : O2,
    d2 i (tt A) = j2 (2^a * (co 2 d + 8*t))

lemma close_of {d : Z2} {z : K} (h : Small i a A) (hd : d2 i z=j2 (co 2 d))
    (he : Deep i (a+3) (tt A-2^a*z)) : Close i a A d := by
  unfold Deep at he
  obtain ⟨t,ht⟩ := he
  refine ⟨h,t,?_⟩
  rw [map_sub,map_mul,hd,map_pow,map_ofNat,←map_ofNat j2 2,←map_pow,←map_mul] at ht
  rw [sub_eq_iff_eq_add.mp ht,←map_add,pow_add]
  congr 1;ring

lemma close_mult (ha : 3≤a) (h : Small i a A) (n : ℕ) : Small i (a+n) (mult n A) := by
  induction n with
  | zero => rwa [mult0,add_zero]
  | succ n ih =>
    rw [multSuc,←Nat.add_assoc]
    exact ih.twice (by omega)

lemma near_rn (ha : 3≤a) (h : Small i a A) (n : ℕ) : Deep i (a+3) (rn n A-tt A) := by
  induction n with
  | zero => rw [rn,mult0,pow_zero,div_one,sub_self];exact deep_zero ..
  | succ n ih =>
    have hg := rn_succ (by omega : 0<a+n) (close_mult ha h n)
    simpa only [sub_add_sub_cancel] using
      (hg.weaken (k:=a+3) (by omega)).add ih

lemma close_row {d : Z2} (ha : 3≤a) (hn : 0<n) (h : Close i a A d) :
    ∃ t : O2, row n A i = 2^a * (co 2 d + 8*t) := by
  obtain ⟨hs,t,ht⟩ := h
  obtain ⟨z,hz⟩ := part_diff' (row_spec i A hn) ht (near_rn ha hs n)
  exact ⟨t+z,by rw [sub_eq_iff_eq_add.mp hz,pow_add];ring⟩

def dirV (d : Z2) (t : V2) : V2 := fun i => co 2 d + 8*t i
def sc (n : ℕ) (t : V2) : V2 := fun i => 2^n * t i

lemma ell_sc (p q r t : V2) (n : ℕ) : ell p q r (sc n t) = 2^n*ell p q r t := by
  have he (i : Bool) : sc n t i = co 2 (2^n)*t i := by rw [sc,map_pow,map_ofNat]
  simp only [ell,c0,c1,c2,c3,he,co,re_mul,im_mul,algebraMap_re,algebraMap_im];ring

lemma cdir (d : Z2) (v : O2) :
    (co 2 d+8*v).re = d+8*v.re ∧ (co 2 d+8*v).im = 8*v.im := by
  rw [←map_ofNat (co 2) 8]
  simp only [co,re_add,im_add,re_mul,im_mul,algebraMap_re,algebraMap_im]
  constructor <;> ring

lemma dir_ell {p q r : V2} (hp : vmod p=p7) (hq : vmod q=q7) (hr : vmod r=r7)
    (d : Z2) (t : V2) :
    2*m128 (ell p q r (dirV d t)) = 64*m128 d ∧
    8*m128 (ell p q r (flipV (dirV d t))) = 0 := by
  have h : (128:ZMod 128) = 0 := by decide
  rw [ell128 hp hq hr,ell128 hp hq hr]
  simp only [c0,c1,c2,flipV,dirV,Bool.false_eq_true,↓reduceIte,re_neg,
    (cdir d (t false)).1,(cdir d (t true)).1,(cdir d (t false)).2,
    map_add,map_mul,map_ofNat,map_neg]
  constructor
  · linear_combination (2*m128 d+14*m128 (t false).re+6*m128 (t true).re+
        11*m128 (t false).im)*h
  · linear_combination (4*m128 d+56*m128 (t false).re-24*m128 (t true).re+
        44*m128 (t false).im)*h

end F82
