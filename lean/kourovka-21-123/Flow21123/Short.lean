import Flow21123.LieToGroup
import Mathlib.Data.Nat.Choose.Dvd

/-!
# Ordinary exponential below degree p

In a nilpotent associative family whose p-fold products vanish, truncation *before*
degree p defines a second exponential. It need not agree with the divided one.
-/

namespace Flow.Short
noncomputable section
open Finset
open scoped Classical

variable {M : Type*} [AddCommGroup M] {ι : Type*} {p m n : ℕ}
variable {f g : Poly ι} {U V : EndZ M}

def coeff (p n : ℕ) (q : ℚ) : ℤ :=
  if h : q ∈ Zp p then (Res.exists_of h n).choose else 0

lemma residue {q : ℚ} (hq : q ∈ Zp p) : Res p n q (coeff p n q) := by
  rw [coeff,dif_pos hq]
  exact (Res.exists_of hq _).choose_spec

def plus (p n : ℕ) (U : EndZ M) :=
  ∑ j ∈ range (p-1), coeff p n ((↑(j+1).factorial : ℚ)⁻¹) • (U^(j+1))

def exp (p n : ℕ) (U : EndZ M) : EndZ M := 1 + plus p n U

def log (p n : ℕ) (U : EndZ M) :=
  ∑ j ∈ range (p-1), coeff p n ((-1)^j*((↑(j+1 : ℕ)):ℚ)⁻¹) • (U^(j+1))

lemma ifact (hp : p.Prime) {j : ℕ} (hj : j < p) : ((j.factorial:ℚ)⁻¹) ∈ Zp p :=
  Zp.unit (Nat.coprime_comm.mp (hp.coprime_iff_not_dvd.mpr fun h =>
    hj.not_ge (hp.dvd_factorial.mp h))) (Nat.factorial_ne_zero j)

variable {S : System ι M p m n}

lemma ev_plus (h : S.Eval 1 f U) : S.Eval 1 (plusP (p-1) f) (plus p n U) := by
  refine System.Eval.sum fun i hi => ?_
  have := mem_range.mp hi
  exact ((h.pow (i+1)).weaken (by omega : 1 ≤ i+1)).smul_res
    (residue (ifact S.prime (by omega)))

lemma ev_exp (h : S.Eval 1 f U) : S.Eval 0 (expP (p-1) f) (exp p n U) := by
  rw [expP_eq]
  exact S.unit.add ((ev_plus h).weaken (by decide))

lemma ev_log (h : S.Eval 1 f U) : S.Eval 1 (logP (p-1) f) (log p n U) := by
  refine System.Eval.sum fun i hi => ?_
  have := mem_range.mp hi
  have hq : ((↑(i+1 : ℕ)):ℚ)⁻¹ ∈ Zp p :=
    Zp.unit (Nat.coprime_comm.mp (S.prime.coprime_iff_not_dvd.mpr fun h' =>
      absurd (Nat.le_of_dvd (Nat.succ_pos i) h') (by omega))) (Nat.succ_ne_zero _)
  exact ((h.pow (i+1)).weaken (by omega : 1 ≤ i+1)).smul_res
    (residue (mul_mem (pow_mem (neg_mem (one_mem _)) i) hq))

/-- Change the word budget to p. No divided term can survive in this system. -/
def system (S : System ι M p m n) (h : ∀ w, p ≤ len w → S.E w = 0) : System ι M p p n where
  E := S.E
  prime := S.prime
  pos := S.prime.pos
  exponent := S.exponent
  image w hw x := ⟨0,by simp [h w hw]⟩
  kill w hw x _ := by simp [h w hw]

variable {T : System ι M p p n}
variable (nil : ∀ w, p ≤ len w → T.E w = 0)
include nil

lemma transfer {i j : ℕ} (hf : T.Eval i f U) (hg : T.Eval j g V) (he : EqLow p f g) : U = V := by
  apply sub_eq_zero.mp
  obtain ⟨F,hF,e⟩ := System.decompose ((hf.weaken (Nat.zero_le _)).sub (hg.weaken (Nat.zero_le _)))
  suffices F = 0 by rw [← e,this]; simp
  ext1 w
  obtain ⟨s,c,hl,hr,hv⟩ := hF w
  rw [hv,Finsupp.zero_apply]
  rcases lt_or_ge (len w) p with hw|hw
  · rw [he w hw,mul_zero] at hr
    exact T.res_zero hr _
  rcases Nat.eq_zero_or_pos s with rfl|hs
  · rw [T.div_zero,nil _ hw,smul_zero]
  have hz : T.divW w s = 0 := by
    obtain ⟨u,v,rfl,hu⟩ := cut w (p*s) (by omega)
    rw [len_mul] at hl
    have hv' : p*s ≤ len v := by omega
    ext x
    obtain ⟨y,hy⟩ := T.deep v s hv' x
    rw [T.atCut hu.ge hv' x y hy,nil u (hu.symm ▸ Nat.le_mul_of_pos_right p hs)]
    rfl
  rw [hz,smul_zero]

lemma cancel (hf : T.Eval 1 f U) : log p n (plus p n U) = U :=
  transfer nil (ev_log (ev_plus hf)) hf ((log_exp hf.high _).mono (by omega))

lemma inverse (hf : T.Eval 1 f U) : exp p n U * exp p n (-U) = 1 := by
  refine transfer nil ((ev_exp hf).mul (ev_exp hf.neg)) T.unit ?_
  have := (exp_add (p-1) hf.high hf.high.neg (Commute.neg_right rfl)).symm
  rw [add_neg_cancel,expP_zero] at this
  exact this.mono (by omega)

omit nil in
lemma lie_low {H : AddSubgroup (EndZ M)} (hb : ∀ X ∈ H, ∀ Y ∈ H, br X Y ∈ H)
    (hT : ∀ i, T.L i ∈ H) (hf : f ∈ LieAdm p 1 1) :
    ∃ g U, U ∈ H ∧ T.Eval 1 g U ∧ EqLow p f g := by
  have hn (w : List ι) : nest T.L w ∈ H := by
    induction w with
    | nil => exact H.zero_mem
    | cons a w ih =>
      by_cases hw : w = []
      · subst w; exact hT a
      rw [nest_cons _ _ hw]
      exact hb _ (hT a) _ ih
  induction hf using AddSubgroup.closure_induction with
  | zero => exact ⟨0,0,H.zero_mem,.zero,.refl _⟩
  | add _ _ _ _ a b =>
    obtain ⟨g,U,hU,hu,eg⟩ := a
    obtain ⟨g',V,hV,hv,eg'⟩ := b
    exact ⟨_,_,H.add_mem hU hV,hu.add hv,eg.add eg'⟩
  | neg _ _ a =>
    obtain ⟨g,U,hU,hu,eg⟩ := a
    exact ⟨_,_,H.neg_mem hU,hu.neg,EqLow.iff.mpr fun w hw => by
      rw [neg_app,neg_app,EqLow.iff.mp eg _ hw]⟩
  | mem _ h =>
    obtain ⟨w,q,s,h1,h2,h3,rfl⟩ := h
    rcases lt_or_ge (len w) p with hw|hw
    · have hs : s = 0 := by
        by_contra! hs
        have := Nat.le_mul_of_pos_right (p-1) (Nat.pos_of_ne_zero hs)
        omega
      rw [hs,pow_zero,one_mul] at h3
      obtain ⟨V,hV,hv⟩ := (T.eval_nest w.toList).smul_mem (hn _) h3
      exact ⟨_,_,hV,hv.weaken h2,.refl _⟩
    · exact ⟨0,0,H.zero_mem,.zero,.of_hi (((nest_hi w.toList).mono hw).scale q) (Hi.zero _)⟩

theorem closed {H : AddSubgroup (EndZ M)} (hb : ∀ X ∈ H, ∀ Y ∈ H, br X Y ∈ H)
    (hT : ∀ i, T.L i ∈ H) (a b : ι) :
    ∃ W ∈ H, exp p n (T.L a) * exp p n (T.L b) = exp p n W := by
  have ha := T.letter a
  have hc := T.letter b
  have hprod : T.Eval 1 (prodP (p-1) (X a) (X b))
      (exp p n (T.L a) * exp p n (T.L b) - 1) := by
    have h1 := ev_plus ha
    have h2 := ev_plus hc
    convert (h1.add h2).add ((h1.mul h2).weaken (by decide : 1 ≤ 1+1)) using 1
    unfold exp System.L
    noncomm_ring
  have hp := T.prime.two_le
  obtain ⟨r,hr,e⟩ := bch_formal T.prime (p-2)
  rw [show p-2+2=p by omega,show p-2+1=p-1 by omega] at e
  let σ : Bool → ι := fun i => if i then b else a
  have h' := LieAdm.rename σ (LieAdm.mono le_rfl (by decide) hr : r ∈ LieAdm p 1 1)
  obtain ⟨g,R,hR,ev,eg⟩ := lie_low hb hT h'
  have e' := e.subst (σ:=fun i => X (σ i)) (fun _ => Hi.letter _)
  simp only [x₀,y₀,map_logP,prodP,map_plusP,map_add,map_mul,subst_X] at e'
  have eq : log p n (exp p n (T.L a) * exp p n (T.L b) - 1) = T.L a + T.L b + R :=
    transfer nil (ev_log hprod) ((ha.add hc).add ev) (e'.trans ((EqLow.refl _).add eg))
  refine ⟨_,H.add_mem (H.add_mem (hT a) (hT b)) hR,?_⟩
  rw [← eq]
  conv_rhs => unfold exp
  have h3 := transfer nil (ev_plus (ev_log hprod)) hprod ((exp_log hprod.high _).mono (by omega))
  unfold exp at h3 ⊢; rw [h3]; abel

end
end Flow.Short
