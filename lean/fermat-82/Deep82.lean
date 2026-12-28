import Reduce82

noncomputable section
namespace F82

set_option maxHeartbeats 1000000
abbrev O2 := O 2
abbrev L2 := L 2
abbrev j2 := jO 2
def Deep (i : Bool) (n : ℕ) (x : K) := ∃ a : O2, d2 i x = j2 (2^n*a)
def LocalU (i : Bool) (x : K) := ∃ u : O2, IsUnit u ∧ d2 i x = j2 u
variable {i : Bool} {m n k : ℕ} {x y : K}

lemma deep0 : Deep i 0 x ↔ ∃ u, d2 i x = j2 u := by simp [Deep]
lemma deep_zero (i : Bool) (n : ℕ) : Deep i n 0 := ⟨0,by simp⟩
lemma deep_one (i : Bool) : Deep i 0 1 := ⟨1,by simp⟩
lemma deep_nat (i : Bool) (n : ℕ) : Deep i 0 n := ⟨n,by simp⟩
lemma deep_two (i : Bool) : Deep i 1 2 := ⟨1,by rw [map_ofNat,pow_one,mul_one,map_ofNat]⟩
lemma deep_pow (i : Bool) (n : ℕ) : Deep i n (2^n) := ⟨1,by rw [mul_one,map_pow,map_pow,map_ofNat,map_ofNat]⟩
lemma deepD (i : Bool) : Deep i 0 D := deep0.mpr ⟨_,dD2 i⟩
lemma deepB (i : Bool) : Deep i 0 B := deep0.mpr ⟨_,dB2 i⟩
lemma deepS (i : Bool) : Deep i 0 S := deep0.mpr ⟨_,d2S i⟩
lemma deepAl (i : Bool) : Deep i 0 alK := deep0.mpr ⟨_,al_d2 i⟩

lemma Deep.weaken (h : Deep i n x) (le : k ≤ n) : Deep i k x := by
  obtain ⟨a,ha⟩ := h
  exact ⟨2^(n-k)*a,by rw [ha,←mul_assoc,←pow_add,Nat.add_sub_of_le le]⟩
lemma Deep.int (h : Deep i n x) : Deep i 0 x := h.weaken (Nat.zero_le _)
lemma Deep.add (h : Deep i n x) (g : Deep i n y) : Deep i n (x+y) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := g
  exact ⟨a+b,by rw [map_add,ha,hb,mul_add,map_add]⟩
lemma Deep.neg (h : Deep i n x) : Deep i n (-x) := by
  obtain ⟨a,ha⟩ := h
  exact ⟨-a,by rw [map_neg,ha,mul_neg,map_neg]⟩
lemma Deep.sub (h : Deep i n x) (g : Deep i n y) : Deep i n (x-y) := by
  rw [sub_eq_add_neg];exact h.add g.neg
lemma Deep.mul (h : Deep i n x) (g : Deep i m y) : Deep i (n+m) (x*y) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := g
  exact ⟨a*b,by rw [map_mul,ha,hb,←map_mul,pow_add,mul_mul_mul_comm]⟩
lemma Deep.left (h : Deep i n x) (g : Deep i 0 y) : Deep i n (y*x) :=
  (g.mul h).weaken (by omega)
lemma Deep.right (h : Deep i n x) (g : Deep i 0 y) : Deep i n (x*y) := (h.mul g).weaken (by omega)
lemma Deep.pow (h : Deep i n x) (k : ℕ) : Deep i (n*k) (x^k) := by
  obtain ⟨a,ha⟩ := h
  exact ⟨a^k,by rw [map_pow,ha,←map_pow,mul_pow,pow_mul]⟩
lemma Deep.scale (h : Deep i n x) (h' : k ≤ n) : Deep i (n-k) (x/2^k) := by
  obtain ⟨a,ha⟩ := h
  refine ⟨a,?_⟩
  rw [map_div₀,map_pow,map_ofNat,div_eq_iff (pow_ne_zero k two_ne_zero),ha,←map_ofNat j2 2,←map_pow,←map_mul,mul_right_comm,←pow_add,Nat.sub_add_cancel h']

lemma LocalU.ne (h : LocalU i x) : x ≠ 0 := by
  obtain ⟨a,ha,he⟩ := h
  exact fun e => j_nz ha.ne_zero (by rw [←he,e,map_zero])
lemma LocalU.int (h : LocalU i x) : Deep i 0 x := by
  obtain ⟨a,_,ha⟩ := h
  exact deep0.mpr ⟨a,ha⟩
lemma LocalU.inv (h : LocalU i x) : LocalU i x⁻¹ := by
  obtain ⟨a,⟨u,rfl⟩,ha⟩ := h
  refine ⟨↑u⁻¹,u⁻¹ |>.isUnit,?_⟩
  rw [map_inv₀,ha]
  exact inv_eq_of_mul_eq_one_right (by rw [←map_mul];simp)
lemma Deep.divU (h : Deep i n x) (g : LocalU i y) : Deep i n (x/y) := by
  rw [div_eq_mul_inv];exact h.right g.inv.int
lemma LocalU.add (h : LocalU i x) (g : Deep i n y) (hn : 0<n) : LocalU i (x+y) := by
  obtain ⟨a,ha,he⟩ := h
  obtain ⟨b,hb⟩ := g.weaken (show 1 ≤ n by omega)
  refine ⟨a+2^1*b,?_,by rw [map_add,he,hb,map_add]⟩
  rw [unit_iff,map_add,map_mul,map_pow]
  have h2 : red 2 2 = 0 := by rw [map_ofNat];decide
  simpa [h2] using unit_iff.mp ha
lemma Deep.oneAdd (h : Deep i n x) (hn : 0<n) : LocalU i (1+x) :=
  LocalU.add ⟨1,isUnit_one,by simp⟩ h hn
lemma Deep.oneSub (h : Deep i n x) (hn : 0<n) : LocalU i (1-x) := by
  rw [sub_eq_add_neg];exact h.neg.oneAdd hn

lemma Deep.sqrt (h : Deep i (2*n) (x^2)) : Deep i n x := by
  obtain ⟨a,ha⟩ := h
  rw [map_pow,mul_comm 2 n,pow_mul,map_mul,map_pow,map_pow,map_ofNat] at ha
  have he : j2 1 * (d2 i (x/2^n))^2 = j2 a := by
    rw [map_one,one_mul,map_div₀,map_pow,map_ofNat,div_pow,ha]
    field_simp
  have hs : Simple (1:O2) := simple1 _ (by rw [map_one];decide)
  obtain ⟨w,hw⟩ := integral hs he
  rw [hw,one_mul,map_pow,←mul_pow] at ha
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ha with hh|hh
  · exact ⟨w,by rw [map_mul,map_pow,map_ofNat,hh]⟩
  · exact ⟨-w,by rw [map_mul,map_pow,map_ofNat,map_neg,mul_neg,hh]⟩

end F82
