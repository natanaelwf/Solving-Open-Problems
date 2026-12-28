import Rational82
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Coprime.Basic

namespace F82

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

lemma test32 : ∀ m n : ZMod 32, 16*m≠0 →
    (∃ u, u^2=4*m^2-13*m*n+8*n^2) → (∃ v, v^2=m^2+7*m*n+2*n^2) →
    (∃ z, z^2=m^2-2*n^2) → n=0 := by decide +kernel

lemma test3 : ∀ m n : ZMod 3, (∃ u, u^2=4*m^2-13*m*n+8*n^2) →
    (∃ v, v^2=m^2+7*m*n+2*n^2) → (∃ z, z^2=2*n^2-m^2) →
    m=0 ∧ n=0 := by decide +kernel

lemma unit_mod {p : ℕ} (x : ℤ) : (x:ZMod p)=0 ↔ (p:ℤ) ∣ x :=
  ZMod.intCast_zmod_eq_zero_iff_dvd _ _

variable {m n u v z : ℤ}
lemma not_both (h : IsCoprime m n) {p : ℕ} (hp : Nat.Prime p) (a : (p:ℤ) ∣ m)
    (b : (p:ℤ) ∣ n) : False :=
  (Nat.prime_iff_prime_int.mp hp).not_isUnit (h.isUnit_of_dvd' a b)

lemma plus_case (h : IsCoprime m n) (hu : u^2=4*m^2-13*m*n+8*n^2)
    (hv : v^2=m^2+7*m*n+2*n^2) (hz : z^2=2*n^2-m^2) : False := by
  obtain ⟨a,b⟩ := test3 m n ⟨u,by simpa only [Int.cast_pow,Int.cast_mul,Int.cast_add,Int.cast_sub,Int.cast_ofNat] using congrArg (Int.cast : ℤ → ZMod 3) hu⟩
    ⟨v,by simpa only [Int.cast_pow,Int.cast_mul,Int.cast_add,Int.cast_sub,Int.cast_ofNat] using congrArg (Int.cast : ℤ → ZMod 3) hv⟩
    ⟨z,by simpa only [Int.cast_pow,Int.cast_mul,Int.cast_add,Int.cast_sub,Int.cast_ofNat] using congrArg (Int.cast : ℤ → ZMod 3) hz⟩
  exact not_both h (by decide : Nat.Prime 3) ((unit_mod _).mp a) ((unit_mod _).mp b)

lemma div32 (h : ¬2 ∣ m) (hu : u^2=4*m^2-13*m*n+8*n^2)
    (hv : v^2=m^2+7*m*n+2*n^2) (hz : z^2=m^2-2*n^2) : 32 ∣ n := by
  have hm : (16:ZMod 32)*m ≠ 0 := by
    intro hh
    have hd : ((16*m:ℤ):ZMod 32) = 0 := by push_cast;exact hh
    rw [unit_mod] at hd
    norm_num at hd
    omega
  have hh := test32 m n hm ⟨u,by simpa only [Int.cast_pow,Int.cast_mul,Int.cast_add,Int.cast_sub,Int.cast_ofNat] using congrArg (Int.cast : ℤ → ZMod 32) hu⟩
    ⟨v,by simpa only [Int.cast_pow,Int.cast_mul,Int.cast_add,Int.cast_sub,Int.cast_ofNat] using congrArg (Int.cast : ℤ → ZMod 32) hv⟩
    ⟨z,by simpa only [Int.cast_pow,Int.cast_mul,Int.cast_add,Int.cast_sub,Int.cast_ofNat] using congrArg (Int.cast : ℤ → ZMod 32) hz⟩
  simpa using (unit_mod _).mp hh

lemma odd_part (n : ℤ) (hn : n ≠ 0) : ∃ k : ℕ, ∃ l : ℤ, ¬2∣l ∧ n=2^k*l := by
  by_cases hd : 2 ∣ n
  · obtain ⟨r,hr⟩ := hd
    obtain ⟨k,l,hl,hk⟩ := odd_part r (fun e => hn (by rw [hr,e,mul_zero]))
    exact ⟨k+1,l,hl,by rw [hr,hk,pow_succ',mul_assoc]⟩
  exact ⟨0,n,hd,by simp⟩
termination_by n.natAbs
decreasing_by omega

lemma decomp32 (h : 32∣n) (hn : n≠0) :
    ∃ a : ℕ, 3≤a ∧ ∃ l : ℤ, ¬2∣l ∧ n=4*(2^a*l) := by
  obtain ⟨j,rfl⟩ := h
  obtain ⟨k,l,hl,hk⟩ := odd_part j (right_ne_zero_of_mul hn)
  exact ⟨k+3,by omega,l,hl,by rw [hk,pow_add];ring⟩

lemma orient_u (hm : ¬2 ∣ m) (hn : 32∣n) (hu : u^2=4*m^2-13*m*n+8*n^2)
    (hv : v^2=m^2+7*m*n+2*n^2) :
    v ≠ 0 ∧ ∃ t c : ℤ, t^2=u^2 ∧ ¬2∣c ∧ t+2*m=4*c := by
  obtain ⟨k,hk⟩ := hn
  have ho : m%2=1 := by omega
  have hmod : (m:ZMod 8)^2=1 := by
    obtain ⟨a,ha⟩ : ∃ a, m=1+2*a := ⟨m/2,by omega⟩
    rw [ha];push_cast
    exact (by decide : ∀ x : ZMod 8, (1+2*x)^2=1) a
  have hu' := congrArg (Int.cast : ℤ → ZMod 8) hu
  have hv' := congrArg (Int.cast : ℤ → ZMod 8) hv
  rw [hk] at hu' hv'
  push_cast at hu' hv'
  rw [hmod,show (32:ZMod 8)=0 by decide] at hu' hv'
  simp only [zero_mul,mul_zero,zero_pow (by decide : 2 ≠ 0),sub_zero,add_zero,mul_one] at hu' hv'
  have hvn : v ≠ 0 := fun e => by rw [e] at hv';norm_num at hv';exact (by decide : (0:ZMod 8) ≠ 1) hv'
  have hd : (u:ZMod 8)=2 ∨ (u:ZMod 8)=6 :=
    (by decide : ∀ y : ZMod 8, y^2=4 → y=2 ∨ y=6) _ hu'
  have ho' : 4 ∣ u-2 := by
    rcases hd with he|he
    · have hh : ((u-2:ℤ):ZMod 8)=0 := by push_cast;rw [he,sub_self]
      rw [unit_mod] at hh;norm_num at hh;omega
    · have hh : ((u-6:ℤ):ZMod 8)=0 := by push_cast;rw [he,sub_self]
      rw [unit_mod] at hh;norm_num at hh;omega
  refine ⟨hvn,?_⟩
  by_cases h : 8∣u+2*m
  · exact ⟨-u,(-u+2*m)/4,neg_sq _,by omega,by omega⟩
  exact ⟨u,(u+2*m)/4,rfl,by omega,by omega⟩
end F82
