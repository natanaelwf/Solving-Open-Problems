import Flow21123.Dual
import Flow21123.Main

namespace Flow
noncomputable section
open Finset

variable {A : Type*} [AddCommGroup A] {p m n : ℕ} {op : A → A → A}

/-- The divided logarithms are contained in the graph of the proposed left
multiplication map. No surjectivity, injectivity or pre-Lie identity is assumed. -/
def LogGraph (N : Base A p m n) (B : IsBrace op) (L : A →+ EndZ A) :=
  ∀ a, ∃ x, N.space.logV (aff N.exponent a (B.star a)) = aff N.exponent x (L x)

namespace Defined
variable {P : Product A} (D : Defined P p m n)

lemma fits_forces [Finite A] (h : D.Stops) {L : A →+ EndZ A}
    (hf : LogGraph D.toBase ((D.shortOrbit h).brace (D.short_onto h)) L) (a : A)
    (ha : D.shortH a = D.H a) : L a = P.L a := by
  haveI := D.ne
  let O := D.shortOrbit h
  obtain ⟨x,hx⟩ := hf (O.W a)
  rw [O.aff_eq (D.short_onto h) D.exponent,O.on_W] at hx
  change D.base.logV (D.shortH a - 1) = _ at hx
  rw [ha,H,D.base.log_Exp (D.small a)] at hx
  have e := LinearMap.congr_fun hx (pt A p n)
  rw [Λ_pt,aff_pt] at e
  obtain rfl : a = x := congrArg Prod.snd e
  apply LinearMap.ext
  intro b
  have e' := LinearMap.congr_fun hx (0,b)
  rw [Λ_vec,aff_vec] at e'
  exact congrArg Prod.snd e'.symm

lemma fits_assoc [Finite A] (h : D.Stops) (hf : LogGraph D.toBase ((D.shortOrbit h).brace (D.short_onto h)) P.L)
    (hb : Function.Bijective D.W) :
    ∃ Ω, Function.RightInverse Ω D.W ∧ IsBrace (law Ω D.V) := by
  haveI := D.ne
  let O := D.shortOrbit h
  obtain ⟨Ω,hl,hr⟩ := Function.bijective_iff_has_inverse.mp hb
  have eq (a : A) : O.F a = D.H (Ω a) := by
    obtain ⟨x,hx⟩ := hf a
    rw [O.aff_eq (D.short_onto h) D.exponent] at hx
    change D.base.logV (O.F a - 1) = D.Λ x at hx
    have hs : Small p m (O.F a - 1) := by
      change Small p m (1 + Short.plus p n (D.Λ (O.Ω a)) - 1)
      rw [add_sub_cancel_left]
      exact Base.small_of_eval (Short.ev_plus (D.eval_X _))
    have e : D.H x = O.F a := by
      rw [H,← hx,D.base.Exp_log hs]; abel
    have e' : D.W x = a := by rw [W,e,O.at_pt (D.short_onto h)]
    rw [← e,← e',hl]
  have e : law Ω D.V = O.op := by
    funext a b
    have h' : ((1,b) : Space A p n) = pt A p n + (0,b) := by ext <;> simp [pt]
    rw [Orbit.op,h',map_add,O.at_pt (D.short_onto h),eq,H_vec,law,Prod.snd_add]
    exact add_assoc _ _ _
  exact ⟨Ω,hr,e.symm ▸ O.brace (D.short_onto h)⟩
end Defined

namespace Obstruction
variable {k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (h1 : 2*k+5 ≤ p) (h2 : p ≤ 3*k+4)

/-- The actual finite brace. -/
def dualOp := ((defined hp hk h1 h2).shortOrbit (stop hp hk h1 h2)).op

theorem dual_fails (L : (M hp hk h1 h2).Ring →+ EndZ (M hp hk h1 h2).Ring) :
    ¬ LogGraph (defined hp hk h1 h2).toBase
      (((defined hp hk h1 h2).shortOrbit (stop hp hk h1 h2)).brace
        ((defined hp hk h1 h2).short_onto (stop hp hk h1 h2))) L := by
  intro hf
  let R := M hp hk h1 h2
  let D := defined hp hk h1 h2
  have e : L = R.product.L := by
    apply AddMonoidHom.ext
    intro x
    obtain ⟨a,ha,rfl⟩ := Model.surj (M:=R) x
    let b : V := fun i n => if i = .y then a i n else 0
    have hb : b ∈ R.Λ := by
      intro i n hn
      change Div p (lat k 0 i n) (if i = .y then a i n else 0)
      split
      · exact ha i n hn
      · exact Div.zero
    have hc := sub_mem ha hb
    have hb' : b .x 0 = 0 := by simp [b]
    have hc' : (a-b) .y 0 = 0 := by simp [b]
    have hL := D.fits_forces (stop hp hk h1 h2) hf _ (short_agrees hp hk h1 h2 hb (.inl hb'))
    have hL' := D.fits_forces (stop hp hk h1 h2) hf _ (short_agrees hp hk h1 h2 hc (.inr hc'))
    rw [Model.cls_sub ha hb,map_sub,map_sub] at hL'
    rw [hL] at hL'
    exact sub_left_injective hL'
  rw [e] at hf
  obtain ⟨Ω,hΩ,B⟩ := D.fits_assoc (stop hp hk h1 h2) hf (W_bij hp hk h1 h2)
  exact not_associative hp hk h1 h2 hΩ B.assoc
end Obstruction

/-- Failure of the inverse even for a putative biadditive product. -/
theorem inverse_failure (hp : p.Prime) (h2 : 2*m ≤ p-1) (h3 : p+2 ≤ 3*m) :
    ∃ (A : Type) (_ : AddCommGroup A) (_ : Finite A) (N : Base A p m 5)
      (op : A → A → A) (B : IsBrace op), Bounds p m B.star ∧ ∀ L, ¬ LogGraph N B L := by
  obtain ⟨k,rfl⟩ : ∃ k, m = k+2 := ⟨m-2,by have := hp.two_le; omega⟩
  have hk : 1 ≤ k := by have := hp.two_le; omega
  have h1 : 2*k+5 ≤ p := by omega
  have h4 : p ≤ 3*k+4 := by omega
  let D := Obstruction.defined hp hk h1 h4
  let h := Obstruction.stop hp hk h1 h4
  exact ⟨_,_,Obstruction.finite hp hk h1 h4,D.toBase,_,((D.shortOrbit h).brace (D.short_onto h)),
    D.short_bounds h,Obstruction.dual_fails hp hk h1 h4⟩

/-- A pre-Lie product satisfying both logarithmic equations exists universally. -/
def InvertibleFlows (p m : ℕ) :=
  ∀ (A : Type) [AddCommGroup A] [Finite A] (n : ℕ) (N : Base A p m n)
    (op : A → A → A) (B : IsBrace op), Bounds p m B.star →
      ∃ P : Product A, Bounds p m P.L ∧ LogGraph N B P.L

theorem inverse_threshold (hp : p.Prime) (_hm : 2 ≤ m) (h2 : 2*m ≤ p-1) :
    InvertibleFlows p m ↔ 3*m ≤ p+1 := by
  constructor
  · intro h
    by_contra! h3
    obtain ⟨A,_,_,N,op,B,hb,hn⟩ := inverse_failure hp h2 (by omega)
    obtain ⟨P,_,he⟩ := h A 5 N op B hb
    exact hn P.L he
  · intro h A _ _ n N op B hb
    let D : BraceSetup B p m n := ⟨N,.inl h,inferInstance,hb⟩
    refine ⟨D.product,D.product_bounds,fun a => ⟨D.Log a,?_⟩⟩
    change D.ℓ a = aff D.exponent _ (D.lin _)
    rw [← D.M_eq,D.M_of (D.ℓ_pt a)]
end
end Flow
