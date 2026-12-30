import Flow21123.Terms

/-! # On the unnormalized product the index branch gives the same law -/
namespace Flow
noncomputable section
variable {A : Type*} [AddCommGroup A] {P Q : Product A} {p m n k : ℕ}

lemma scaled_term (D : Defined P p m n) (hk : 0 < k) (he : ∀ x : A, p^(k*(p-1)) • x = 0)
    (hL : ∀ a b, P.L a b = p^k • Q.L a b)
    {j : ℕ} (hj : 0 < j) (a x z : A) :
    Allowed P p m (Test.idx p) a x j z ↔ Allowed P p m (val p) a x j z := by
  by_cases h : p ∣ j
  · simp only [Test.idx,h,if_true,Allowed]
  by_cases h' : j < p
  · simp only [Test.idx,h,if_false,Test.val_below D.prime h',Allowed]
  have hpj : p+1 ≤ j := by
    have : j ≠ p := by rintro rfl; exact h (dvd_refl _)
    omega
  have hp := D.prime
  have ht := D.two
  have hm := D.pos
  have hj' : p-1+val p j ≤ j-1 := by
    have hb := budget hp hj
    change (p-1)*val p j + 1 ≤ j at hb
    have h1 : 2 ≤ p-1 := by omega
    have h2 := Nat.mul_le_mul_right (val p j - 1) h1
    rw [Nat.mul_sub (p-1),mul_one] at h2
    have h3 := Nat.mul_le_mul_right (val p j) h1
    by_cases hz : val p j = 0 <;> omega
  have pw (i : ℕ) (b : A) : (P.L a ^ i) b = p^(k*i) • (Q.L a ^ i) b := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ',Module.End.mul_apply,hL,ih,map_nsmul,← mul_smul,← pow_add,
        Nat.mul_succ,add_comm k (k*i),pow_succ',Module.End.mul_apply]
  have hz (i : ℕ) (hi : p-1 ≤ i) (b : A) : (P.L a ^ i) b = 0 := by
    obtain ⟨l,hl⟩ := pow_dvd_pow p (Nat.mul_le_mul_left k hi)
    rw [pw,hl,mul_smul,he]
  have h0 : Allowed P p m (val p) a x j 0 := by
    let s := val p j
    have hs : s ≤ k*s := Nat.le_mul_of_pos_left s hk
    obtain ⟨l,hl⟩ := pow_dvd_pow p hs
    have hms := Nat.le_mul_of_pos_left s hm
    have ht' : 2*(m*s) ≤ j-1 := two_val D.toBase hj
    refine ⟨s,l • (Q.L a ^ s) x,by change s+m*s ≤ _; omega,?_,?_⟩
    · rw [pw,hl,mul_smul]
    · rw [hz _ (by unfold s; omega),smul_zero]
  constructor
  · rintro ⟨i,y,hi,hy,hz'⟩
    rw [Test.idx,if_neg h,pow_zero,one_smul] at hy
    rw [hy,← Module.End.mul_apply,← pow_add,Nat.sub_add_cancel (by omega),hz _ (by omega)] at hz'
    obtain ⟨u,hu⟩ := units_exist hp n
    have h1 := D.unit_smul hu hj z
    rw [smul_comm,hz',smul_zero] at h1
    exact h1 ▸ h0
  · intro ha
    rw [D.unique hj ha h0]
    exact ⟨0,x,by simp [Test.idx,h],by simp [Test.idx,h],by rw [Nat.sub_zero,hz _ (by omega),smul_zero]⟩

theorem factor_index {op : A → A → A} {B : IsBrace op} (E : BraceSetup B p m n)
    (hr : 3*m ≤ p+1) (i : ℕ) (hk : 0 < k) (he : ∀ x : A, p^(k*(p-1)) • x = 0) :
    let R := E.factor i (p^k)
    ∀ W V, Flexible R p m (Test.idx p) (Test.idx p) W V ↔ Flexible R p m (val p) (val p) W V := by
  intro R W V
  let D := E.factor_setup hr i (p^k)
  have hq (a : A ⧸ torsion A p i) : p^(k*(p-1)) • a = 0 := by
    obtain ⟨b,rfl⟩ := QuotientAddGroup.mk'_surjective (torsion A p i) a
    rw [← map_nsmul,he,map_zero]
  have hL (a b) : R.L a b = p^k • (E.factor i 1).L a b := by
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective (torsion A p i) a
    obtain ⟨y,rfl⟩ := QuotientAddGroup.mk'_surjective (torsion A p i) b
    change (E.factor i (p^k)).L (factorMap A p i x) (factorMap A p i y) =
      p^k • (E.factor i 1).L (factorMap A p i x) (factorMap A p i y)
    rw [E.factor_apply,E.factor_apply,one_smul,map_nsmul]
  have h {j : ℕ} (hj : 0 < j) := scaled_term D.toDefined hk hq hL hj
  constructor <;> rintro ⟨U,Y,hu,hy,hh⟩
  · exact ⟨U,Y,fun a j hj => (h hj _ _ _).mp (hu a j hj),
      fun a b j hj => (h hj _ _ _).mp (hy a b j hj),hh⟩
  · exact ⟨U,Y,fun a j hj => (h hj _ _ _).mpr (hu a j hj),
      fun a b j hj => (h hj _ _ _).mpr (hy a b j hj),hh⟩
end
end Flow
