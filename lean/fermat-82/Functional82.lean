import Coordinates82

noncomputable section
namespace F82
open QuadraticAlgebra
set_option maxHeartbeats 1500000
set_option maxRecDepth 16384

abbrev VX (A : Type) [CommRing A] := Bool → Ext (2:A)
section
variable {A : Type} [CommRing A]
def c0 (x : VX A) := (x false).re
def c1 (x : VX A) := (x true).re
def c2 (x : VX A) := (x false).im
def c3 (x : VX A) := (x true).im
def mn (i j k : VX A → A) (p q r : VX A) : A :=
  i p*(j q*k r-k q*j r)-j p*(i q*k r-k q*i r)+k p*(i q*j r-j q*i r)
def ell (p q r x : VX A) : A :=
  -(mn c1 c2 c3 p q r)*c0 x + mn c0 c2 c3 p q r*c1 x -
  mn c0 c1 c3 p q r*c2 x + mn c0 c1 c2 p q r*c3 x

lemma ellP (p q r : VX A) : ell p q r p = 0 := by unfold ell mn;ring
lemma ellQ (p q r : VX A) : ell p q r q = 0 := by unfold ell mn;ring
lemma ellR (p q r : VX A) : ell p q r r = 0 := by unfold ell mn;ring
lemma ell_sub (p q r x y : VX A) : ell p q r (x-y) = ell p q r x - ell p q r y := by
  simp only [ell,c0,c1,c2,c3,Pi.sub_apply,re_sub,im_sub];ring
lemma ell_add (p q r x y : VX A) : ell p q r (x+y) = ell p q r x + ell p q r y := by
  simp only [ell,c0,c1,c2,c3,Pi.add_apply,re_add,im_add];ring
lemma ell0 (p q r : VX A) : ell p q r 0 = 0 := by simp [ell,c0,c1,c2,c3]
end

variable {p q r x y : V2} {n : ℕ}
lemma ell_dvd (p q r : V2) (h : ∀ i, (2:O2)^n ∣ x i) : (2:Z2)^n ∣ ell p q r x := by
  have he (i : Bool) : (2:Z2)^n ∣ (x i).re ∧ (2:Z2)^n ∣ (x i).im := by
    obtain ⟨w,hw⟩ := h i
    rw [hw,←map_ofNat (co 2) 2,←map_pow]
    simp only [co,re_mul,im_mul,algebraMap_re,algebraMap_im,mul_zero,zero_mul,add_zero]
    exact ⟨dvd_mul_right ..,dvd_mul_right ..⟩
  unfold ell
  exact dvd_add (dvd_sub (dvd_add (dvd_mul_of_dvd_right (he false).1 _)
    (dvd_mul_of_dvd_right (he true).1 _)) (dvd_mul_of_dvd_right (he false).2 _))
    (dvd_mul_of_dvd_right (he true).2 _)

def vmod (x : V2) : VX (ZMod 128) := fun i => redN 7 (x i)
lemma map_ell (p q r x : V2) :
    m128 (ell p q r x) = ell (vmod p) (vmod q) (vmod r) (vmod x) := by
  simp only [ell,mn,map_mul,map_sub,map_add,map_neg];rfl

def p7 : VX (ZMod 128) := fun i => if i then ⟨78,40⟩ else ⟨38,104⟩
def q7 : VX (ZMod 128) := fun i => if i then ⟨72,112⟩ else ⟨86,84⟩
def r7 : VX (ZMod 128) := fun i => if i then ⟨124,110⟩ else ⟨83,42⟩
lemma vp : vmod pR = p7 := by
  funext i
  simp only [vmod,pR,FR,map_add,map_mul,map_ofNat,red7_al,redN_pi]
  revert i;decide +kernel
lemma vq : vmod qR = q7 := by
  funext i
  simp only [vmod,qR,FR,map_add,map_mul,map_ofNat,red7_al,redN_pi]
  revert i;decide +kernel
lemma vr : vmod rR = r7 := by
  funext i
  simp only [vmod,rR,FR,map_add,map_mul,map_ofNat,red7_al,redN_pi]
  revert i;decide +kernel

lemma ell128 (hp : vmod p=p7) (hq : vmod q=q7) (hr : vmod r=r7) (x : V2) :
    m128 (ell p q r x) = 112*m128 (c0 x)+48*m128 (c1 x)+88*m128 (c2 x) := by
  rw [map_ell,hp,hq,hr,ell]
  rw [show -mn c1 c2 c3 p7 q7 r7 = 112 by decide +kernel,
    show mn c0 c2 c3 p7 q7 r7 = 48 by decide +kernel,
    show mn c0 c1 c3 p7 q7 r7 = -88 by decide +kernel,
    show mn c0 c1 c2 p7 q7 r7 = 0 by decide +kernel]
  rw [zero_mul,add_zero,neg_mul,sub_neg_eq_add];rfl
def flipV (p : V2) : V2 := fun i => if i then -p i else p i
def flipV7 : VX (ZMod 128) := fun i => if i then -p7 i else p7 i
lemma flip_ell (hp : vmod p=p7) (hq : vmod q=q7) (hr : vmod r=r7) :
    m128 (ell p q r (flipV p)) = 64 := by
  have hf : vmod (flipV p) = flipV7 := by
    funext i
    have he := congrFun hp i
    cases i
    · exact he
    change redN 7 (-p true) = -p7 true
    rw [map_neg];exact congrArg Neg.neg he
  rw [map_ell,hp,hq,hr,hf];decide +kernel

end F82
