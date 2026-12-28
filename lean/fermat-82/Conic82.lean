import Residues82
import Mathlib.RingTheory.Int.Basic

namespace F82

variable {a b c L z : ℤ}
lemma oddCoprime (ha : ¬ 2 ∣ a) : IsCoprime a 2 := by
  obtain ⟨k,hk⟩ : ∃ k, a=1+2*k := ⟨a/2,by omega⟩
  exact ⟨1,-k,by rw [hk];ring⟩

lemma split_square (ha : 0≤a) (hc : IsCoprime a b) (he : a*b=c^2) :
    ∃ m : ℤ, 0≤m ∧ a=m^2 := by
  have hg : IsUnit (gcd a.natAbs b.natAbs) := by
    have h := (Int.isCoprime_iff_nat_coprime.mp hc).gcd_eq_one
    rw [Nat.isUnit_iff];exact h
  have h := congrArg Int.natAbs he
  rw [Int.natAbs_mul,Int.natAbs_pow] at h
  obtain ⟨m,hm⟩ := exists_eq_pow_of_mul_eq_pow hg h
  refine ⟨m,by omega,?_⟩
  have h' := congrArg (Nat.cast : ℕ → ℤ) hm
  rwa [Int.natAbs_of_nonneg ha,Nat.cast_pow] at h'

lemma factor_pair (ha : 0≤a) (hb : 0≤b) (hc : IsCoprime a b)
    (ho : ¬2∣a) (he : a*b=2*L^2) :
    ∃ m n : ℤ, 0<m ∧ ¬2∣m ∧ IsCoprime m n ∧ a=m^2 ∧ b=2*n^2 ∧ L=m*n := by
  have hd : 2∣b := by
    obtain ⟨x,y,hxy⟩ := oddCoprime ho
    exact ⟨x*L^2+y*b,by linear_combination x*he-b*hxy⟩
  obtain ⟨w,hw⟩ := hd
  have hw' : 0≤w := by omega
  have h : a*w=L^2 := by rw [hw] at he;linarith
  have co := hc.of_isCoprime_of_dvd_right (show w∣b from ⟨2,by rw [hw,mul_comm]⟩)
  obtain ⟨m,hm,hm'⟩ := split_square ha co h
  obtain ⟨n,_,hn⟩ := split_square hw' co.symm (by rw [mul_comm,h])
  have hd' : m ∣ a := by rw [hm',sq];exact dvd_mul_right _ _
  have hg : IsCoprime m n := (co.of_isCoprime_of_dvd_left hd').of_isCoprime_of_dvd_right
    (by rw [hn,sq];exact dvd_mul_right _ _)
  have he' : ¬2∣m := fun hh => ho (hh.trans hd')
  have hp : 0<m := by omega
  rw [hm',hn,←mul_pow] at h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h.symm with h|h
  · exact ⟨m,n,hp,he',hg,hm',by rw [hw,hn],h⟩
  · exact ⟨m,-n,hp,he',hg.neg_right,hm',by rw [hw,hn,neg_sq],by rw [h,mul_neg]⟩

lemma conic (ha : 0<a) (ho : ¬2∣a) (hc : IsCoprime a L) (he : a^2-8*L^2=z^4) :
    ∃ m n : ℤ, 0<m ∧ ¬2∣m ∧ IsCoprime m n ∧ a=m^2+2*n^2 ∧ L=m*n ∧
      (z^2=m^2-2*n^2 ∨ z^2=2*n^2-m^2) := by
  have hl : z^2 ≤ a := by nlinarith [sq_nonneg L,sq_nonneg z]
  have hz : ¬2∣z^2 := by
    intro hh
    apply ho
    have hp : Prime (2:ℤ) := Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 2)
    apply hp.dvd_of_dvd_pow (n:=2)
    obtain ⟨q,hq⟩ := hh
    exact ⟨4*L^2+2*q^2,by linear_combination he+(z^2+2*q)*hq⟩
  obtain ⟨x,y,hx,hy⟩ : ∃ x y : ℤ, 2*x=a+z^2 ∧ 2*y=a-z^2 :=
    ⟨(a+z^2)/2,(a-z^2)/2,by omega,by omega⟩
  have hs : a=x+y := by omega
  have hd : z^2=x-y := by omega
  have hxy : x*y=2*L^2 := by
    rw [hs,show z^4=(z^2)^2 by ring] at he
    rw [hd] at he;linarith
  have cc : IsCoprime a (2*L^2) := (oddCoprime ho).mul_right hc.pow_right
  rw [←hxy,hs] at cc
  have cx := cc.of_isCoprime_of_dvd_right (dvd_mul_right x y)
  have co : IsCoprime x y := by
    obtain ⟨u,v,hu⟩ := cx
    exact ⟨u+v,u,by linear_combination hu⟩
  have hz0 := sq_nonneg z
  by_cases h : 2 ∣ x
  · obtain ⟨m,n,hm,hm',g,h1,h2,h3⟩ :=
      factor_pair (a:=y) (by omega) (by omega) co.symm (by omega) (by rw [mul_comm,hxy])
    exact ⟨m,n,hm,hm',g,by rw [hs,h1,h2,add_comm],h3,Or.inr (by rw [hd,h1,h2])⟩
  obtain ⟨m,n,hm,hm',g,h1,h2,h3⟩ := factor_pair (by omega) (by omega) co h hxy
  exact ⟨m,n,hm,hm',g,by rw [hs,h1,h2],h3,Or.inl (by rw [hd,h1,h2])⟩
end F82
