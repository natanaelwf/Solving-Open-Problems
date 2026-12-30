import Flow21123.FactorRigidity

/-! # Domain of the consecutive pullbacks on normalized factors -/
namespace Flow.Mixed
noncomputable section
variable {p m d c : ℕ}

abbrev Cover (p d : ℕ) := ZMod (p^(1+d)) × Test.R p (2*p+d)

def cover (p d : ℕ) : Product (Cover p d) := ofProduct (fun x y => (0,p*x.2*y.2))
  (fun x y z => by ext <;> simp; ring) (fun x y z => by ext <;> simp; ring)
  (fun x y z => by ext <;> simp; ring)
lemma cover_L (x y : Cover p d) : (cover p d).L x y = (0,p*x.2*y.2) := rfl

lemma cover_bounds (hm : 2 ≤ m) : Bounds p m (cover p d).L := by
    refine Bounds.mono (by decide) ?_ hm
    rw [bounds_iff (by decide)]
    constructor
    · intro w x hw
      match w with
      | [a] => exact ⟨(0,a.2*x.2),by rw [word_cons,word_nil,mul_one,cover_L]; ext <;> simp [mul_assoc]⟩
      | [] | _::_::_ => simp at hw
    · intro w x hw hx
      have h : (p:Test.R p (2*p+d)) * x.2 = 0 := by
        have h1 : p • x.2 = 0 := congrArg Prod.snd hx
        rwa [nsmul_eq_mul] at h1
      match w with
      | [a,b] =>
        rw [word_cons,word_cons,word_nil,mul_one,Module.End.mul_apply,cover_L,cover_L]
        refine Prod.ext rfl ?_
        change (p:Test.R p (2*p+d)) * a.2 * (p * b.2 * x.2) = 0
        linear_combination (p:Test.R p (2*p+d)) * a.2 * b.2 * h
      | [] | [_] | _::_::_::_ => simp at hw

def firstMap (p d : ℕ) : ZMod (p^(1+d)) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p (by omega : 1+d ≠ 0)) _

def reduce (p d : ℕ) : Cover p d →+ B p where
  toFun x := (firstMap p d x.1,Test.reduceHom p (2*p) d x.2)
  map_zero' := by simp
  map_add' := by intros; simp

lemma onto (p d : ℕ) : Function.Surjective (reduce p d) := by
  rintro ⟨x,y⟩
  have h : Function.Surjective (firstMap p d) :=
    ZMod.castHom_surjective (dvd_pow_self p (by omega : 1+d ≠ 0))
  have g : Function.Surjective (Test.reduceHom p (2*p) d) :=
    ZMod.castHom_surjective (pow_dvd_pow p (Nat.le_add_right _ d))
  obtain ⟨a,rfl⟩ := h x
  obtain ⟨b,rfl⟩ := g y
  exact ⟨(a,b),rfl⟩

lemma kernel (hp : p.Prime) (x : Cover p d) :
    reduce p d x = 0 ↔ p^d • x = 0 := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have h (a : ZMod (p^(1+d))) : firstMap p d a = 0 ↔ p^d • a = 0 := by
    rw [← ZMod.natCast_zmod_val a]
    rw [map_natCast,nsmul_eq_mul,← Nat.cast_mul,ZMod.natCast_eq_zero_iff,
        ZMod.natCast_eq_zero_iff]
    generalize a.val = v
    rw [Nat.add_comm 1 d,pow_add,pow_one]
    exact (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos d)).symm
  change (firstMap p d x.1,Test.reduceHom p (2*p) d x.2) = (0,0) ↔
    (p^d • x.1,p^d • x.2) = (0,0)
  simp only [Prod.mk.injEq,h,Test.reduce_zero hp]

lemma presentation (hp : p.Prime) (h11 : 11 ≤ p) (hc : c = 2 ∨ c = 4) :
    let k := 2*p
    let d := c*k
    let N := 1+d+(2*p+d)
    ∃ (op : Cover p d → Cover p d → Cover p d) (S : IsBrace op)
      (E : BraceSetup S p ((p-1)/4) N), Nat.card (Cover p d) = p^N ∧
      (∀ x : Cover p d, p^(k*(p-1)) • x = 0) ∧ Function.Surjective (reduce p d) ∧
      (∀ x, reduce p d x = 0 ↔ p^d • x = 0) ∧
      ∀ a b, reduce p d (E.product.L a b) = (prod p).L (reduce p d a) (reduce p d b) := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  intro k d N
  obtain ⟨h1,h2,h3⟩ := quarter (by omega) hp
  have ha : Nat.card (Cover p d) = p^N := by
    simp [Cover,Test.R,N,Nat.card_eq_fintype_card,ZMod.card,pow_add]
  let D : Setup (cover p d) p ((p-1)/4) N :=
    ⟨⟨⟨hp,h1,h2,exponent ha hp.pos⟩,cover_bounds (by omega)⟩,.inl h3⟩
  refine ⟨D.op,D.brace,D.braceSetup,ha,fun x => ?_,onto p d,kernel hp,?_⟩
  · have hb : 2*p+d ≤ k*(p-1) := by
      rw [show 2*p+d = k*(1+c) by unfold d k; ring]
      exact Nat.mul_le_mul_left k (by omega)
    have hz {s : ℕ} (hs : s ≤ k*(p-1)) (a : ZMod (p^s)) : p^(k*(p-1)) • a = 0 := by
      rw [nsmul_eq_mul,(ZMod.natCast_eq_zero_iff _ _).mpr (pow_dvd_pow p hs),zero_mul]
    exact Prod.ext (hz (by omega) x.1) (hz hb x.2)
  · rw [D.recover]
    intro x y
    rw [cover_L,L]
    simp [reduce]

lemma as_factor (hp : p.Prime) (h11 : 11 ≤ p) (hc : c = 2 ∨ c = 4) :
    NormalizedFactor (prod p) p ((p-1)/4) c := by
  obtain ⟨op,S,E,h⟩ := presentation hp h11 hc
  exact ⟨_,_,op,S,_,2*p,E,reduce p (c*(2*p)),by omega,by omega,h⟩

/-- Even on the normalized factors the consecutive formula needs a domain
condition. The function here fixes zero, and its 2p-fold iterate is legal on
the whole subgroup p^(2p)B. The two-fold iterate needed in degree 2p fails. -/
theorem factor_failure (hp : p.Prime) (h11 : 11 ≤ p) (hc : c = 2 ∨ c = 4) :
    NormalizedFactor (prod p) p ((p-1)/4) c ∧
    ∃ d : Domain p (B p) → B p, Pullback p d ∧ (∀ x, x.1 = 0 → d x = 0) ∧
      (∀ a : B p, Calc 0 d 0 (2*p) (p^(2*p) • a) 0) ∧
      (∀ z v, ¬ Literal (prod p) p ((p-1)/4) d z (0,1) (0,1) (2*p) v) ∧
      ∃ y, p^val p (2*p) • y = ((prod p).L (0,1) ^ ((p-1)/4*val p (2*p)-1)) (0,1) ∧
        ((prod p).L (0,1) ^ (2*p-(p-1)/4*val p (2*p))) y ≠ 0 := by
  have hm : 2 ≤ (p-1)/4 := by omega
  obtain ⟨d,h,hz,hd,hv⟩ := failure hp hm (by omega)
  refine ⟨as_factor hp h11 hc,d,h,hz,fun a => ?_,hd,hv⟩
  rw [(defined hp hm (by omega)).exponent]
  suffices ∀ t, Calc 0 d 0 t 0 0 from this _
  intro t
  induction t with
  | zero => exact .start _
  | succ t ih =>
    let z : Domain p (B p) := ⟨0,0,smul_zero _⟩
    have hh := Calc.div z ih
    rwa [hz z rfl] at hh

end
end Flow.Mixed
