import Initial82

noncomputable section
namespace F82
open scoped Classical
open QuadraticAlgebra
set_option maxHeartbeats 500000

abbrev V2 := Bool → O2
abbrev Z2 := ℤ_[2]
def integralPart (i : Bool) (x : K) : O2 :=
  if h : ∃ a, d2 i x = j2 a then h.choose else 0

variable {n : ℕ} {i : Bool} {x y : K} {a b : O2}
lemma part_spec (h : Deep i n x) : d2 i x = j2 (integralPart i x) := by
  have he := deep0.mp h.int
  rw [integralPart,dite_eq_left he];exact he.choose_spec
lemma part_eq (he : d2 i x = j2 a) : integralPart i x = a :=
  j_inj ((part_spec (deep0.mpr ⟨a,he⟩)).symm.trans he)
lemma part_zero (i : Bool) : integralPart i 0 = 0 := part_eq (by simp)
lemma part_dvd (h : Deep i n x) : (2:O2)^n ∣ integralPart i x := by
  obtain ⟨a,ha⟩ := h
  exact ⟨a,part_eq ha⟩
lemma part_diff (hx : Deep i 0 x) (hy : Deep i 0 y) (h : Deep i n (x-y)) :
    (2:O2)^n ∣ integralPart i x-integralPart i y := by
  rw [←part_eq (i:=i) (a:=integralPart i x-integralPart i y) (x:=x-y) (by rw [map_sub,part_spec hx,part_spec hy,map_sub])]
  exact part_dvd h
lemma part_diff' (hx : d2 i x = j2 a) (hy : d2 i y = j2 b) (h : Deep i n (x-y)) :
    (2:O2)^n ∣ a-b := by
  rw [←part_eq hx,←part_eq hy]
  exact part_diff (deep0.mpr ⟨_,hx⟩) (deep0.mpr ⟨_,hy⟩) h

lemma repr_add (hx : d2 i x = j2 a) (hy : d2 i y = j2 b) : d2 i (x+y) = j2 (a+b) := by
  rw [map_add,hx,hy,map_add]
lemma repr_sub (hx : d2 i x = j2 a) (hy : d2 i y = j2 b) : d2 i (x-y) = j2 (a-b) := by
  rw [map_sub,hx,hy,map_sub]

def FR (a b c d : O2) (i : Bool) := a+b*alO i+c*piO 2+d*(alO i*piO 2)
def pR := FR 854 200 360 704
def qR := FR 370 954 156 140
def rR := FR 385 461 290 468
lemma map_cp (i : Bool) : d2 i cp = j2 (pR i) := by
  simp only [cp,four,pR,FR,map_add,map_mul,map_ofNat,al_d2,d2S,j2]
lemma map_cq (i : Bool) : d2 i cq = j2 (qR i) := by
  simp only [cq,four,qR,FR,map_add,map_mul,map_ofNat,al_d2,d2S,j2]
lemma map_cr (i : Bool) : d2 i cr = j2 (rR i) := by
  simp only [cr,four,rR,FR,map_add,map_mul,map_ofNat,al_d2,d2S,j2]

def m128 : Z2 →+* ZMod 128 := PadicInt.toZModPow 7
lemma m128_eq (z : Z2) : m128 z = 0 ↔ (2:Z2)^7 ∣ z := zero_modN z
lemma red7eq (h : (2:O2)^7 ∣ a-b) : redN 7 a = redN 7 b := by
  rw [←sub_eq_zero,←map_sub];exact (redN_zero _).mpr h
lemma m128_seven : m128 (2^7) = 0 := by rw [m128_eq]
lemma same128 {x y : Z2} (h : 2^7 ∣ x-y) : m128 x=m128 y := by
  rw [←sub_eq_zero,←map_sub];exact (m128_eq _).mpr h

lemma red7_al (i : Bool) : redN 7 (alO i) = if i then 103 else -102 := by
  have h : IsUnit (al true+102) := by
    rw [modunit]
    simp only [al,↓reduceIte,map_add,map_sub,map_one,map_ofNat,alpha2_mod];decide
  have hv : (2:Z2)^7 ∣ al true-103 := by
    apply h.dvd_mul_right.mp
    exact ⟨-82,by linear_combination al_sq true⟩
  obtain ⟨k,hk⟩ := hv
  have ha : al true = 103+2^7*k := by linear_combination hk
  have hb : al false = -102-2^7*k := by
    have j : al false+al true = 1 := by simp [al]
    linear_combination j-ha
  have hz : (2:OA 7)^7 = 0 := by decide +kernel
  cases i <;> simp only [alO,ha,hb,Bool.false_eq_true,↓reduceIte,map_add,map_sub,map_neg,
    map_mul,map_pow,map_ofNat,hz,zero_mul,add_zero,sub_zero]

end F82
