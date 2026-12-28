import At41

noncomputable section
namespace F82
open QuadraticAlgebra

abbrev OA (n : ℕ) := Ext (2:ZMod (2^n))
def redN (n : ℕ) : O 2 →+* OA n where
  toFun x := ⟨PadicInt.toZModPow n x.re,PadicInt.toZModPow n x.im⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' a b := by ext <;> simp
  map_mul' a b := by ext <;> simp [map_ofNat]

lemma zero_modN {n : ℕ} (a : ℤ_[2]) :
    PadicInt.toZModPow n a = 0 ↔ (2:ℤ_[2])^n ∣ a := by
  rw [← RingHom.mem_ker,PadicInt.ker_toZModPow,Ideal.mem_span_singleton];norm_num
lemma redN_co (n : ℕ) (a : ℤ_[2]) : redN n (co 2 a) =
    ⟨PadicInt.toZModPow n a,0⟩ := by ext <;> simp [redN,co]
lemma redN_pi (n : ℕ) : redN n (piO 2) = ⟨0,1⟩ := by ext <;> simp [redN,piO,root]

lemma redN_zero {n : ℕ} (x : O 2) : redN n x = 0 ↔ (2:O 2)^n ∣ x := by
  constructor
  · intro h
    have hr := congrArg re h
    have hi := congrArg im h
    simp only [redN,RingHom.coe_mk,MonoidHom.coe_mk,OneHom.coe_mk,re_zero,im_zero] at hr hi
    obtain ⟨a,ha⟩ := (zero_modN _).mp hr
    obtain ⟨b,hb⟩ := (zero_modN _).mp hi
    refine ⟨⟨a,b⟩,?_⟩
    rw [←map_ofNat (co 2) 2,←map_pow]
    ext <;> simp only [co,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,algebraMap_re,algebraMap_im,ha,hb] <;> ring
  rintro ⟨z,rfl⟩
  rw [map_mul,map_pow,map_ofNat]
  have hh : (2:OA n)^n = 0 := by
    rw [←map_ofNat (algebraMap (ZMod (2^n)) (OA n)) 2,←map_pow]
    have hl : (2:ZMod (2^n))^n = 0 := by simpa only [Nat.cast_pow,Nat.cast_ofNat] using (ZMod.natCast_self (2^n))
    rw [hl,map_zero]
  rw [hh,zero_mul]

lemma simple1 (x : O 2) (h : redN 1 x ≠ 0) : Simple x := by
  unfold Simple;rw [pi_sq];norm_num
  simpa using mt (redN_zero x).mpr h

lemma al7 : ∃ k : ℤ_[2], al true = 7+32*k := by
  have hu : IsUnit (al true+6) := by
    rw [modunit]
    simp only [al,↓reduceIte,map_add,map_sub,map_one,map_ofNat,alpha2_mod];decide
  have hd : (32:ℤ_[2]) ∣ al true-7 := by
    apply hu.dvd_mul_right.mp
    exact ⟨-1,by linear_combination al_sq true⟩
  obtain ⟨k,hk⟩ := hd
  exact ⟨k,by linear_combination hk⟩
def k7 := al7.choose
lemma al7e : al true = 7+32*k7 := al7.choose_spec
lemma al26e : al false = -6-32*k7 := by
  have h : al false+al true = 1 := by simp [al]
  linear_combination h-al7e
def alO (i : Bool) := co 2 (al i)
def D2 (i : Bool) : O 2 := -68+13*alO i+(45-8*alO i)*piO 2
def e2 (i : Bool) := D2 i * (1+piO 2)
def f2 (i : Bool) := D2 i * (-2-piO 2)
def B2 (i : Bool) := e2 i * f2 i
lemma al_d2 (i : Bool) : d2 i alK = jO 2 (alO i) := by
  apply mul_left_cancel₀ (show (2:L 2) ≠ 0 by exact NeZero.ne _)
  rw [←map_ofNat (d2 i) 2,←map_mul,alK2,map_add,map_one,d2r,rho,map_sub,map_mul,map_ofNat,
    map_ofNat,map_one,alO];ring
lemma dD2 (i : Bool) : d2 i D = jO 2 (D2 i) := by
  simp only [D,D2,map_add,map_neg,map_sub,map_mul,map_ofNat,al_d2,d2S]
lemma de2 (i : Bool) : d2 i e = jO 2 (e2 i) := by
  simp only [e,e2,map_add,map_mul,map_one,dD2,d2S]
lemma df2 (i : Bool) : d2 i f = jO 2 (f2 i) := by
  simp only [f,f2,map_sub,map_mul,map_neg,map_ofNat,dD2,d2S]
lemma dB2 (i : Bool) : d2 i B = jO 2 (B2 i) := by rw [B,B2,map_mul,de2,df2,map_mul]

def base2 (o : Bool) (j : Idx) : O 2 := (if o && j.1 && j.2.1 then
    9 + co 2 (8+16*k7)*piO 2 else
    opt j.1 (9+alO o*(piO 2-1)) * opt j.2.1 (2+piO 2)) *
    opt j.2.2 (13+8*piO 2)

lemma base2map (o : Bool) (i : Idx) : d2 o (code i) ≃₂ jO 2 (base2 o i) := by
  have mp (j : Bool) (x : O 2) : jO 2 (opt j x) = opt j (jO 2 x) := by
    cases j <;> simp [opt]
  have hs : d2 o (code i) = jO 2
      (opt i.1 (9+alO o*(piO 2-1)) * opt i.2.1 (2+piO 2) * opt i.2.2 (13+8*piO 2)) := by
    rw [code,rep,show opt false bst = 1 from rfl,mul_one,←mul_assoc,eta,a2_eq,gam_eq,
      map_add inc,map_ofNat inc,←S,map_add inc,map_mul inc,map_ofNat inc,map_ofNat inc,←S]
    simp only [map_mul,opt_map,mp,map_add,map_sub,map_one,map_ofNat,al_d2,d2S]
  rw [hs,base2]
  split
  · rename_i h
    simp only [Bool.and_eq_true] at h
    have hc : piO 2 ^2 = 2 := by simpa using pi_sq 2
    rw [h.1.1,h.1.2,h.2]
    refine ⟨jO 2 (piO 2),?_⟩
    rw [←map_pow,←map_mul]
    congr 1
    simp only [opt,↓reduceIte,alO,al7e,map_add,map_ofNat,map_mul]
    ring_nf
    simp only [show piO 2 ^ 3 = 2*piO 2 by rw [pow_succ,hc],hc];ring
  exact Same.refl _
end F82
