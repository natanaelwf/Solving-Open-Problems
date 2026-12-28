import Obstruction82

noncomputable section
namespace F82
open QuadraticAlgebra
set_option maxHeartbeats 450000
set_option maxRecDepth 10000
variable {x y : K} {i : Bool} {n : ℕ}

lemma localM (h : LocalU i x) (g : LocalU i y) : LocalU i (x*y) := by
  obtain ⟨u,hu,he⟩ := h
  obtain ⟨v,hv,hf⟩ := g
  exact ⟨u*v,hu.mul hv,by rw [map_mul,he,hf,map_mul]⟩
lemma localD (h : LocalU i x) (g : LocalU i y) : LocalU i (x/y) := by
  rw [div_eq_mul_inv];exact localM h g.inv

lemma natD (i : Bool) (k : ℕ) [k.AtLeastTwo] : Deep i 0 (OfNat.ofNat k) :=
  deep0.mpr ⟨OfNat.ofNat k,by rw [map_ofNat,map_ofNat]⟩

lemma intD (i : Bool) (k : ℤ) : Deep i 0 k :=
  deep0.mpr ⟨k,by rw [map_intCast,map_intCast]⟩

lemma halfD (h : Deep i (n+1) x) : Deep i n (x/2) := by
  simpa only [pow_one,Nat.add_sub_cancel] using h.scale (k:=1) (by omega)
lemma oneU {x : K} (h : Deep i n (x-1)) (hn : 0<n) : LocalU i x := by
  simpa only [add_sub_cancel] using h.oneAdd hn

lemma product_integral {z : K} (h : Deep i 0 (z*(z+1))) : Deep i 0 z := by
  obtain ⟨w,hw⟩ := deep0.mp h
  obtain ⟨a,t,ht,hat⟩ := norm_rep (d2 i z)
  have he : a*(a+t) = w*t^2 := by
    apply j_inj
    rw [map_mul,map_add,map_mul,map_pow,←hat,←hw,map_mul,map_add,map_one]
    ring
  have hu : IsUnit t := by
    rcases ht with ht|ht
    · rw [ht];exact isUnit_one
    rw [ht] at he
    apply unit_iff.mpr
    intro hh
    have hf := congrArg (red 2) he
    simp [hh] at hf
  obtain ⟨b,hb⟩ := hu.dvd (a:=a)
  refine deep0.mpr ⟨b,mul_right_cancel₀ (j_nz hu.ne_zero) ?_⟩
  rw [hat,hb,map_mul,mul_comm]

attribute [local irreducible] Deep d2
set_option maxHeartbeats 180000 in
lemma branches (h : Deep i 5 (x^2-1)) : Deep i 4 (x-1) ∨ Deep i 4 (-x-1) := by
  let z := (x-1)/2
  have he : Deep i 3 (z*(z+1)) := by
    rw [show z*(z+1)=(x^2-1)/2^2 by unfold z;ring]
    exact (h.scale (k:=2) (by decide)).weaken (by decide)
  obtain ⟨u,hu⟩ := deep0.mp (product_integral he.int)
  by_cases hz : IsUnit u
  · right
    have hh := he.divU (show LocalU i z from ⟨u,hz,hu⟩)
    rw [mul_div_cancel_left₀ _ (LocalU.ne (show LocalU i z from ⟨u,hz,hu⟩))] at hh
    rw [show -x-1 = -(2*(z+1)) by unfold z;ring]
    exact ((deep_two i).mul hh).neg.weaken (by decide)
  left
  have hz' : LocalU i (z+1) := by
    have hr : red 2 u = 0 := not_not.mp (mt unit_iff.mpr hz)
    refine ⟨u+1,unit_iff.mpr ?_,by rw [map_add,map_one,hu,map_add,map_one]⟩
    rw [map_add,map_one,hr,zero_add];decide
  have hh := he.divU hz'
  rw [mul_div_cancel_right₀ _ hz'.ne] at hh
  rw [show x-1 = 2*z by unfold z;ring]
  exact ((deep_two i).mul hh).weaken (by decide)

lemma lift_odd_div {m l : ℤ} (hm : ¬2∣m) (hl : ¬2∣l) :
    ∃ d : Z2, IsUnit d ∧ ∀ i, d2 i ((l:K)/m)=j2 (co 2 d) := by
  have aux {a : ℤ} (ha : ¬2∣a) : IsUnit (a:Z2) := by
    rw [modunit,map_intCast]
    exact fun h => ha ((ZMod.intCast_zmod_eq_zero_iff_dvd a 2).mp h)
  have hu := aux hm
  obtain ⟨d,hd⟩ := hu.dvd (a:=(l:Z2))
  have hg : IsUnit d := isUnit_of_mul_isUnit_right (hd ▸ aux hl : IsUnit ((m:Z2)*d))
  refine ⟨d,hg,fun i => ?_⟩
  rw [map_div₀,div_eq_iff (show d2 i (m:K) ≠ 0 by
    rw [map_intCast,←map_intCast (j2.comp (co 2)),RingHom.comp_apply]
    exact j_nz (hu.map (co 2)).ne_zero)]
  have he := congrArg (j2.comp (co 2)) hd
  rw [map_mul,map_intCast,map_intCast,RingHom.comp_apply] at he
  rw [map_intCast,map_intCast,he,mul_comm]

end F82
