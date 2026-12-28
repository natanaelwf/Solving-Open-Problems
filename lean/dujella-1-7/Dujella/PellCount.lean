import Dujella.PellGap
import Dujella.Divisor

noncomputable section
namespace D17.Pell
open Set
variable {α : Type} {S : Set α} {D H U : ℤ}
theorem dvd_nat {d : ℕ} (hn : H ≠ 0) (hd : (d:ℤ) ∣ H) : d ∈ H.natAbs.divisors :=
  Nat.mem_divisors.mpr ⟨by simpa using Int.natAbs_dvd_natAbs.mpr hd,Int.natAbs_ne_zero.mpr hn⟩

theorem bucket_small (hu : Large U) {x y : ℤ} (h0 : 0 < x+y) (h1 : x+y ≤ U^1200) :
    bucket x y < U.toNat := by
  have he := Nat.pow_log_le_self 2 (pow_ne_zero 4 (show (x+y).toNat ≠ 0 by omega))
  have ha : ((2^(bucket x y) : ℕ):ℤ) ≤ U^5000 := by
    apply le_trans (Int.ofNat_le.mpr he)
    rw [Nat.cast_pow,Int.toNat_of_nonneg h0.le]
    exact (pow_le_pow_left₀ h0.le h1 4).trans (by rw [← pow_mul]; exact hu.grow (by decide))
  have hh := hu.tau _ (Nat.two_pow_pos _) ha
  rw [Nat.divisors_prime_pow Nat.prime_two,Finset.card_map,Finset.card_range] at hh
  omega

theorem norm_pos {x y : ℤ} (hH : H ≠ 0) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (he : x^2-D*y^2=H) : 0 < x+y := by
  by_contra! hn
  rw [show x=0 by omega,show y=0 by omega] at he
  simp [← he] at hH

theorem primitive_bound (hu : Large U) (hD : 0 < D) (hsf : Squarefree D)
    (hH : H ≠ 0) (hb : |H| ≤ U^5000)
    (X Y : α → ℤ) (hi : InjOn X S)
    (hv : ∀ a ∈ S, 0 ≤ X a ∧ 0 ≤ Y a ∧ X a+Y a ≤ U^1200 ∧
      X a^2-D*Y a^2 = H ∧ Int.gcd (X a) (Y a) = 1) :
    size S ≤ (U:ℝ)^2 := by
  by_cases hn : S.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp hn,size_empty]; exact sq_nonneg _
  obtain ⟨a,ha⟩ := hn
  let R (i : α) := residue D (X i) (Y i)
  let code (i : α) := (Int.gcd H (R i-R a),bucket (X i) (Y i))
  have hres (i : α) (h : i ∈ S) :
      H ∣ X i - R i*Y i ∧ H ∣ R i^2-D :=
    primitive_residue (hv i h).2.2.2.1 (hv i h).2.2.2.2
  let T := (H.natAbs.divisors : Set ℕ) ×ˢ Iio U.toNat
  have ht : T.Finite := (Finset.finite_toSet _).prod (finite_Iio _)
  refine (size_inj ht code ?_ ?_).trans ?_
  · intro i h
    obtain ⟨hx,hy,hb',he,_⟩ := hv i h
    exact ⟨dvd_nat hH Int.gcd_dvd_left,bucket_small hu (norm_pos hH hx hy he) hb'⟩
  · intro i h j k he
    obtain ⟨hx,hy,_,he1,_⟩ := hv i h
    obtain ⟨hu',hv',_,he2,_⟩ := hv j k
    have hc := same_root_class hsf hH (hres a ha).2 (hres i h).2 (hres j k).2
      (congrArg Prod.fst he)
    have hd := determinant (hres i h).1 (hres j k).1 hc
    exact hi h k (bucket_unique hD hH hx hy hu' hv' he1 he2 hd (congrArg Prod.snd he)).1
  · have h1 : (U.toNat:ℝ) = U := by exact_mod_cast Int.toNat_of_nonneg hu.pos.le
    unfold T
    rw [size_prod,size_Iio,h1,sq]
    exact mul_le_mul_of_nonneg_right (hu.divisors hH hb) hu.rpos.le

theorem count_bound (hu : Large U) (hD : 0 < D) (hsf : Squarefree D)
    (hH : H ≠ 0) (hb : |H| ≤ U^5000) (hf : S.Finite)
    (X Y : α → ℤ) (hi : InjOn X S)
    (hv : ∀ a ∈ S, 0 ≤ X a ∧ 0 ≤ Y a ∧ X a+Y a ≤ U^1200 ∧ X a^2-D*Y a^2 = H) :
    size S ≤ (U:ℝ)^3 := by
  let g (a : α) := Int.gcd (X a) (Y a)
  have hg (i : α) (h : i ∈ S) : (g i:ℤ) ∣ H := by
    rw [← (hv i h).2.2.2]
    exact dvd_sub (dvd_pow Int.gcd_dvd_left (by decide))
      (dvd_mul_of_dvd_right (dvd_pow Int.gcd_dvd_right (by decide)) _)
  refine (fiber_le hf g (Finset.finite_toSet H.natAbs.divisors) (fun i h =>
    dvd_nat hH (hg i h)) (C:=(U:ℝ)^2) ?_).trans ?_
  · intro d hd
    let F := {a ∈ S | g a = d}
    by_cases hne : F.Nonempty
    swap
    · change size F ≤ _
      rw [not_nonempty_iff_eq_empty.mp hne,size_empty]; exact sq_nonneg _
    have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
    have hd1 : 0 < (d:ℤ) := by exact_mod_cast hd0
    let x (i : α) := X i / d
    let y (i : α) := Y i / d
    have hx (i : α) (h : i ∈ F) : (d:ℤ)*x i = X i := by
      apply Int.mul_ediv_cancel'
      rw [← h.2]
      exact Int.gcd_dvd_left
    have hy (i : α) (h : i ∈ F) : (d:ℤ)*y i = Y i := by
      apply Int.mul_ediv_cancel'
      rw [← h.2]
      exact Int.gcd_dvd_right
    have he (i : α) (h : i ∈ F) : (d:ℤ)^2*(x i^2-D*y i^2) = H := by
      rw [← (hv i h.1).2.2.2,← hx i h,← hy i h]
      ring
    obtain ⟨a,ha⟩ := hne
    let M := x a^2-D*y a^2
    have hm : M ≠ 0 := fun e => hH (by rw [← he a ha,show x a^2-D*y a^2=0 from e,mul_zero])
    have hmb : |M| ≤ U^5000 := by
      apply le_trans _ hb
      rw [← he a ha,abs_mul]
      exact le_mul_of_one_le_left (abs_nonneg M) (by
        rw [abs_of_nonneg (sq_nonneg _)]
        exact one_le_pow₀ (show 1 ≤ (d:ℤ) from hd1))
    refine primitive_bound (S:=F) hu hD hsf hm hmb x y ?_ ?_
    · intro i hi' j hj he'
      apply hi hi'.1 hj.1
      rw [← hx i hi',← hx j hj,he']
    · intro i h
      obtain ⟨hi',hj',hl,_⟩ := hv i h.1
      have hx' : 0 ≤ x i := Int.ediv_nonneg hi' hd1.le
      have hy' : 0 ≤ y i := Int.ediv_nonneg hj' hd1.le
      refine ⟨hx',hy',?_,mul_left_cancel₀ (pow_ne_zero 2 hd1.ne') ((he i h).trans (he a ha).symm),?_⟩
      · rw [← hx i h,← hy i h,← mul_add] at hl
        exact le_trans (le_mul_of_one_le_left (add_nonneg hx' hy') (show 1 ≤ (d:ℤ) from hd1)) hl
      · unfold x y
        rw [← h.2]
        exact Int.gcd_div_gcd_div_gcd (show 0 < g i by rw [h.2]; exact hd0)
  · rw [pow_succ' (U:ℝ) 2]
    exact mul_le_mul_of_nonneg_right (hu.divisors hH hb) (sq_nonneg _)
end D17.Pell
