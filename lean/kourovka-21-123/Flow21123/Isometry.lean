import Flow21123.Pairs
/-! # The orbit map is a bijective isometry throughout the domain of the series -/
namespace Flow
noncomputable section
variable {A : Type*} [AddCommGroup A] {P : Product A} {p m n : ℕ}
open Pairs
namespace Defined
variable (D : Defined P p m n)

lemma pair_left (u : ℕ) (x : pairs A u) :
    Left A u ((defined D u).W x) = D.W (Left A u x) :=
  (defined D u).map_orbit D (fun _ _ => rfl) x

lemma pair_right (u : ℕ) (x : pairs A u) :
    Right A u ((defined D u).W x) = D.W (Right A u x) :=
  (defined D u).map_orbit D (fun _ _ => rfl) x

lemma pair_witness (u : ℕ) {v w z : pairs A u} (h : p • z = v-w)
    (hl : Left A u v = Left A u w) :
    ∃ t, (u*p) • t = Right A u v - Right A u w := by
  obtain ⟨t,ht⟩ := show ∃ t, u • t = Right A u z - Left A u z from z.property
  refine ⟨t,?_⟩
  rw [mul_comm u p,mul_smul,ht,smul_sub,← map_nsmul,← map_nsmul,h,map_sub,map_sub,hl,sub_self,sub_zero]

theorem isometry (s : ℕ) (a b : A) :
    (∃ t, p^s • t = D.W b - D.W a) ↔ ∃ t, p^s • t = b-a := by
  constructor
  · induction s with
    | zero => intro _; exact ⟨b-a,by simp⟩
    | succ s ih =>
      rintro ⟨t,ht⟩
      rw [pow_succ,mul_smul] at ht
      obtain ⟨v,hv⟩ := ih ⟨p • t,ht⟩
      let u := p^s
      let x : pairs A u := ⟨(a,b),v,hv⟩
      let y := diag u a
      let z : pairs A u := ⟨(0,u • t),t,by simp⟩
      have hw : p • z = (defined D u).W x - (defined D u).W y := by
        apply Pairs.eq
        · rw [map_nsmul,map_sub,D.pair_left,D.pair_left]
          change p • (0 : A) = D.W a - D.W a
          simp
        · rw [map_nsmul,map_sub,D.pair_right,D.pair_right]
          change p • u • t = D.W b - D.W a
          rw [smul_comm]; exact ht
      obtain ⟨w,hw'⟩ := (defined D u).first_inj ⟨z,hw⟩
      rw [pow_succ]
      exact pair_witness u hw' rfl
  · rintro ⟨t,ht⟩
    let x : pairs A (p^s) := ⟨(a,b),t,ht⟩
    let y := (defined D (p^s)).W x
    have e : ∃ w, p^s • w = Right A (p^s) y - Left A (p^s) y := y.property
    rw [show y = _ from rfl,D.pair_left,D.pair_right] at e
    exact e

/-- One lifting step. The first component of the pair is kept fixed. -/
lemma improve {u : ℕ} (a b : A) (h : ∃ t, u • t = b - D.W a) :
    ∃ x t, (u*p) • t = b - D.W x := by
  let y : pairs A u := ⟨(D.W a,b),h⟩
  let E := defined D u
  obtain ⟨v,z,hz⟩ := E.first_surj y
  have he := congrArg (Left A u) hz
  rw [map_nsmul,map_sub,D.pair_left] at he
  obtain ⟨c,hc⟩ := D.first_inj (x:=Left A u v) (y:=a) ⟨_,he⟩
  let x := v - p • diag u c
  have hx : Left A u x = a := by
    dsimp only [x]
    rw [map_sub,map_nsmul,show Left A u (diag u c) = c from rfl,hc]
    abel
  have hr : reduce (pairs A u) p (E.W x) = reduce (pairs A u) p y := by
    rw [E.first_map,show reduce (pairs A u) p x = reduce (pairs A u) p v from
      same_first.mpr ⟨-diag u c,by dsimp only [x]; rw [smul_neg]; abel⟩,← E.first_map]
    exact same_first.mpr ⟨z,hz⟩
  obtain ⟨w,hw⟩ := same_first.mp hr.symm
  have hl : Left A u y = Left A u (E.W x) := by rw [D.pair_left,hx]; rfl
  obtain ⟨t,ht⟩ := pair_witness u hw hl
  rw [D.pair_right] at ht
  exact ⟨_,_,ht⟩

theorem bijective : Function.Bijective D.W := by
  constructor
  · intro a b e
    obtain ⟨x,hx⟩ := (D.isometry n b a).mp ⟨0,by simp [e]⟩
    rw [D.exponent] at hx
    exact sub_eq_zero.mp hx.symm
  · intro b
    have step (s : ℕ) : ∃ a t, p^s • t = b - D.W a := by
      induction s with
      | zero => exact ⟨0,b-D.W 0,by simp⟩
      | succ s ih =>
        obtain ⟨a,t,ht⟩ := ih
        rw [pow_succ]
        exact D.improve a b ⟨t,ht⟩
    obtain ⟨a,t,ht⟩ := step n
    rw [D.exponent] at ht
    exact ⟨a,(sub_eq_zero.mp ht.symm).symm⟩

end Defined

theorem orbit_bijective (D : Defined P p m n) {W : A → A} {V : A → A → A}
    (h : Flexible P p m (val p) (val p) W V) :
    Function.Bijective W ∧ ∀ s a b, (∃ t, p^s • t = W b - W a) ↔ ∃ t, p^s • t = b-a := by
  obtain ⟨rfl,rfl⟩ := D.canonical.mp h
  exact ⟨D.bijective,D.isometry⟩

theorem orbit_pseudo (D : Defined P p m n) {k : ℕ} (hA : Nat.card A = p^k)
    {W : A → A} {V : A → A → A} (h : Flexible P p m (val p) (val p) W V) :
    ∃ Ω, Function.LeftInverse Ω W ∧ Function.RightInverse Ω W ∧ IsPseudobrace p k (law Ω V) := by
  obtain ⟨rfl,rfl⟩ := D.canonical.mp h
  have l := Function.leftInverse_invFun D.bijective.1
  have r := Function.rightInverse_invFun D.bijective.2
  exact ⟨_,l,r,D.pseudobrace hA l r⟩
end
end Flow
