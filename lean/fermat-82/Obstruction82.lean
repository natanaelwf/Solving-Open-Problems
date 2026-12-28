import Directions82
import Certified82

noncomputable section
namespace F82
set_option maxHeartbeats 500000

variable {A : Pt} {a k : ℕ} {d : Z2}

theorem same_sign (ha : 3 ≤ a) (hd : IsUnit d) (h : ∀ i, Close i a A d) : False := by
  let k := a+4
  have hk : 4 ≤ k := by omega
  have hk' : 0 < k := by omega
  have he := annihilate hk' (show a+7 ≤ 2*k by omega) A
  choose t ht using fun i => close_row ha hk' (h i)
  have hr : row k A = sc a (dirV d t) := funext ht
  rw [val,hr,Lk,ell_sc,pow_add,mul_dvd_mul_iff_left (pow_ne_zero _ two_ne_zero)] at he
  have hv := (dir_ell (certP hk) (certQ hk) (certR hk) d t).1
  rw [(m128_eq _).mpr he,mul_zero] at hv
  have hh := (hd.map m128).dvd_mul_right (a:=0) (b:=64)
  have hz := hh.mp (show (0:ZMod 128) ∣ 64*m128 d by rw [←hv])
  exact (show (64:ZMod 128) ≠ 0 by decide) (zero_dvd_iff.mp hz)

lemma close_shift {i : Bool} (hk : 4 ≤ k) (ha : 3 ≤ a) (h : Close i a (A + -P) d) :
    ∃ t : O2, (2:O2)^7 ∣ (row k P i + 2^a * (co 2 d + 8*t))-row k A i := by
  have hk' : 0 < k := by omega
  obtain ⟨t,ht⟩ := close_row ha hk' h
  have h' := row_add i hk' A (-P)
  rw [row_neg hk',Pi.neg_apply,ht] at h'
  refine ⟨t,?_⟩
  convert (pow_dvd_pow _ (show 7 ≤ 2*k by omega)).trans h' using 1
  ring

theorem opposite (ha : 3 ≤ a)
    (h : Close false a (A + -P) d) (h' : Close true a (-A + -P) d) : False := by
  have hk : 4 ≤ 4 := by decide
  obtain ⟨u,hu⟩ := close_shift hk ha h
  obtain ⟨v,hv⟩ := close_shift hk ha h'
  rw [row_neg (by decide),Pi.neg_apply] at hv
  let t : V2 := fun i => if i then v else u
  let w := flipV (row 4 P)+sc a (flipV (dirV d t))
  have he : ∀ i, (2:O2)^7 ∣ w i-row 4 A i := by
    intro i
    cases i
    · exact hu
    · simp only [w,Pi.add_apply,flipV,sc,dirV,t,↓reduceIte,mul_neg]
      convert dvd_neg.mpr hv using 1
      ring
  have hz := (m128_eq _).mpr (vanish (k:=4) (by decide) (by decide) A w he)
  have hl := (dir_ell (certP hk) (certQ hk) (certR hk) d t).2
  unfold w Lk at hz
  rw [ell_add,ell_sc,map_add,map_mul,map_pow,map_ofNat,flip_ell (certP hk) (certQ hk) (certR hk)] at hz
  have hpow : (2:ZMod 128)^a = 2^(a-3)*8 := by
    rw [show (8:ZMod 128)=2^3 by decide,←pow_add,Nat.sub_add_cancel ha]
  rw [hpow,mul_assoc,hl,mul_zero,add_zero] at hz
  exact (by decide : (64:ZMod 128) ≠ 0) hz

theorem obstruct (ha : 3 ≤ a) (hd : IsUnit d)
    (hs : ∀ i, Close i a (A + -P) d ∨ Close i a (-A + -P) d) : False := by
  rcases hs false with h|h <;> rcases hs true with h'|h'
  · exact same_sign ha hd (A:=A + -P) (by rintro (_|_) <;> assumption)
  · exact opposite ha h h'
  · exact opposite ha h (by rwa [neg_neg])
  · exact same_sign ha hd (A:=-A + -P) (by rintro (_|_) <;> assumption)
end F82
