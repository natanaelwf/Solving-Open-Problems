import Flow21123.Series
import Flow21123.Short
import Flow21123.Correspondence

namespace Flow
noncomputable section
open Finset

variable {A : Type*} [AddCommGroup A] {P : Product A} {p m n : ℕ}

/-- An exponential with a free action at the distinguished point. -/
structure Orbit (A : Type*) [AddCommGroup A] (p n : ℕ) where
  H : A → EndZ (Space A p n)
  fst : ∀ a x, (H a x).1 = x.1
  zero : H 0 = 1
  inv : ∀ a, H a * H (-a) = 1
  closed : ∀ a b, ∃ c, H a * H b = H c
  inj : Function.Injective H
  fix : ∀ a, H a (pt A p n) = pt A p n → a = 0

namespace Orbit
variable (O : Orbit A p n)
def W (a : A) := (O.H a (pt A p n)).2
lemma base (a : A) : O.H a (pt A p n) = (1,O.W a) := Prod.ext (O.fst _ _) rfl
theorem W_inj : Function.Injective O.W := by
  intro a b h
  have he : O.H a (pt A p n) = O.H b (pt A p n) := by rw [base,base,h]
  obtain ⟨c,hc⟩ := O.closed (-b) a
  have hi : O.H (-b) * O.H b = 1 := by simpa using O.inv (-b)
  have hz : c = 0 := O.fix c (by
    rw [← hc,Module.End.mul_apply,he,← Module.End.mul_apply,hi]; rfl)
  rw [hz,O.zero] at hc
  apply O.inj
  calc O.H a = O.H b * (O.H (-b) * O.H a) := by rw [← mul_assoc,O.inv,one_mul]
    _ = O.H b := by rw [hc,mul_one]

def Ω := Function.invFun O.W
lemma left : Function.LeftInverse O.Ω O.W := Function.leftInverse_invFun O.W_inj
def F (a : A) := O.H (O.Ω a)
def op (a b : A) := (O.F a (1,b)).2
lemma on_W (a : A) : O.F (O.W a) = O.H a := by rw [F,O.left a]
variable (surj : Function.Surjective O.W)
include surj
lemma right : Function.RightInverse O.Ω O.W :=
  Function.rightInverse_invFun surj
lemma at_pt (a : A) : O.F a (pt A p n) = (1,a) := by rw [F,base,O.right surj a]
lemma regular (a b : A) (e : O.F a = O.F b) : a = b :=
  congrArg Prod.snd (show ((1,a) : Space A p n) = (1,b) by rw [← O.at_pt surj,← O.at_pt surj,e])
omit surj in
lemma F_zero : O.F 0 = 1 := by
  have h : O.W 0 = 0 := by rw [W,O.zero]; rfl
  simpa only [h,O.zero] using O.on_W 0
lemma mul (a b : A) : O.F (O.op a b) = O.F a * O.F b := by
  obtain ⟨c,hc⟩ := O.closed (O.Ω a) (O.Ω b)
  change O.F a * O.F b = O.H c at hc
  have h : O.W c = O.op a b := by rw [W,← hc,Module.End.mul_apply,at_pt _ surj]; rfl
  rw [← h,O.on_W,hc]

theorem brace : IsBrace O.op where
  assoc a b c := O.regular surj _ _ (by simp only [mul _ surj,mul_assoc])
  idL a := O.regular surj _ _ (by rw [mul _ surj,F_zero,one_mul])
  idR a := O.regular surj _ _ (by rw [mul _ surj,F_zero,mul_one])
  inverse a := by
    refine ⟨O.W (-O.Ω a), O.regular surj _ _ ?_, O.regular surj _ _ ?_⟩
    · rw [mul _ surj,F_zero,on_W]; exact O.inv _
    · rw [mul _ surj,F_zero,on_W,F]; simpa using O.inv (-O.Ω a)
  brace a b c := by
    have e : ((1,b+c) : Space A p n) = (1,b) - pt A p n + (1,c) := by ext <;> simp [pt]
    simp only [op,e,map_add,map_sub,at_pt _ surj,Prod.snd_add,Prod.snd_sub]

lemma aff_eq (hk : ∀ x : A, p^n • x = 0) [NeZero (p^n)] (a : A) :
    aff hk a ((O.brace surj).star a) = O.F a - 1 := by
  refine space_ext ?_ fun x => ?_
  · rw [aff_pt,LinearMap.sub_apply,at_pt _ surj]
    exact Prod.ext (by simp [pt]) (by simp [pt])
  · have e : ((1,x) : Space A p n) = pt A p n + (0,x) := by ext <;> simp [pt]
    rw [aff_vec,LinearMap.sub_apply,Module.End.one_apply,IsBrace.star_apply,op,e,map_add,at_pt _ surj]
    exact Prod.ext (by simp [F,O.fst]) (by simp)
end Orbit

namespace Defined
variable (D : Defined P p m n)

def orbitOf (hc : ∀ a b, ∃ c, D.H a * D.H b = D.H c) : Orbit A p n :=
  ⟨D.H,fun a x => by have h := congrArg Prod.fst (D.H_apply a x); exact h,D.H_zero,D.H_neg,hc,D.H_inj,fun _ => D.H_fix⟩

theorem ontoOf (hc : ∀ a b, ∃ c, D.H a * D.H b = D.H c) : Function.Surjective D.W := by
  have key (d : ℕ) : ∀ i z, 2*(m*n) ≤ i+d → D.Reach i z → ∃ a, D.H a (pt A p n) = (1,z) := by
    induction d with
    | zero =>
      rintro i z hd ⟨f,U,hf,hi,hz⟩
      have : U = 0 := System.vanish (hf.weaken (by decide)) (hi.mono (by omega))
      rw [this] at hz
      have hz0 : z = 0 := (congrArg Prod.snd hz).symm
      exact ⟨0,by rw [H_zero,hz0]; rfl⟩
    | succ d ih =>
      intro i z hd hz
      obtain ⟨z',hz',e⟩ := D.reach_step hz
      obtain ⟨b,hb⟩ := ih (i+1) z' (by omega) hz'
      obtain ⟨c,hc⟩ := hc z b
      refine ⟨c,?_⟩
      rw [← hc,Module.End.mul_apply,hb,← e,← Module.End.mul_apply,H_neg]; rfl
  intro z
  obtain ⟨a,ha⟩ := key (2*(m*n)) 1 z (by omega) (D.reach_one z)
  exact ⟨a,congrArg Prod.snd ha⟩

theorem braceOf (hc : ∀ a b, ∃ c, D.H a * D.H b = D.H c) :
    ∃ Ω, Function.LeftInverse Ω D.W ∧ Function.RightInverse Ω D.W ∧ IsBrace (law Ω D.V) := by
  let O := D.orbitOf hc
  refine ⟨O.Ω,O.left,O.right (D.ontoOf hc),?_⟩
  have he : law O.Ω D.V = O.op := by
    funext a b
    have e : ((1,b) : Space A p n) = pt A p n + (0,b) := by ext <;> simp [pt]
    rw [Orbit.op,e,map_add,O.at_pt (D.ontoOf hc),Prod.snd_add]
    change a+b+D.V (O.Ω a) b = a + (D.H (O.Ω a) (0,b)).2
    rw [H_vec,add_assoc]
  rw [he]; exact O.brace (D.ontoOf hc)

/-- All ordinary words of p affine letters vanish. -/
def Stops (D : Defined P p m n) := ∀ w, p ≤ len w → D.S.E w = 0

lemma stops_of (h : ∀ (w : List A) x, w.length+1 = p → word P.L w x = 0) : D.Stops := by
  intro w hw
  have hp := D.prime.pos
  obtain ⟨u,v,rfl,hu⟩ := cut w (p-1) (by omega)
  rw [len_mul] at hw
  obtain ⟨a,l,hv⟩ := List.exists_cons_of_ne_nil (l:=v.toList) (by
    intro he
    have : len v = 0 := by rw [len,he]; rfl
    omega)
  ext1 x
  change (FreeMonoid.lift D.Λ (u*v)) x = 0
  rw [map_mul,Module.End.mul_apply,FreeMonoid.lift_apply,FreeMonoid.lift_apply,hv,
    List.map_cons,List.prod_cons,Module.End.mul_apply]
  let z := D.Λ a ((l.map D.Λ).prod x)
  have hz : z = (0,z.2) := rfl
  change (u.toList.map D.Λ).prod z = 0
  rw [hz]
  have hp := D.prime.pos
  change (u.toList.map (fun a => aff D.exponent a (P.L a))).prod (0,z.2) = 0
  rw [prod_vec D.exponent,h _ _ (by change len u + 1 = p; omega)]
  rfl

def shortH (D : Defined P p m n) (a : A) := Short.exp p n (D.Λ a)
def shortOrbit (h : D.Stops) : Orbit A p n := by
  let T := Short.system D.S h
  have ht : ∀ w, p ≤ len w → T.E w = 0 := h
  have ev (a : A) : T.Eval 1 (X a) (D.Λ a) := by
    have he : T.L a = D.Λ a := FreeMonoid.lift_eval_of _ _
    rw [← he]; exact T.letter a
  have can (a : A) : Short.log p n (Short.plus p n (D.Λ a)) = D.Λ a := Short.cancel ht (ev a)
  refine ⟨D.shortH,?_,?_,?_,?_,?_,?_⟩
  · intro a x
    rw [shortH,Short.exp,LinearMap.add_apply,Module.End.one_apply,Prod.fst_add,add_eq_left,
      Short.plus,LinearMap.sum_apply,Prod.fst_sum]
    refine sum_eq_zero fun i _ => ?_
    rw [LinearMap.smul_apply,Prod.smul_fst,pow_succ',Module.End.mul_apply]
    exact smul_zero _
  · rw [shortH,map_zero,Short.exp,Short.plus]
    simp
  · intro a
    rw [shortH,shortH,map_neg]
    exact Short.inverse ht (ev a)
  · intro a b
    have he (a : A) : T.L a = D.Λ a := FreeMonoid.lift_eval_of _ _
    obtain ⟨_,⟨c,rfl⟩,hc⟩ := Short.closed ht D.family.bracket (fun i => ⟨i,(he i).symm⟩) a b
    rw [he,he] at hc
    exact ⟨c,hc⟩
  · intro a b he
    have he' := congrArg (Short.log p n) (add_left_cancel
      (show 1 + Short.plus p n (D.Λ a) = 1 + Short.plus p n (D.Λ b) from he))
    rw [can,can] at he'
    exact congrArg Prod.snd (show ((0,a) : Space A p n) = (0,b) by rw [← D.Λ_pt,← D.Λ_pt,he'])
  · intro a he
    rw [shortH,Short.exp,LinearMap.add_apply,Module.End.one_apply,add_eq_left] at he
    have e : Short.log p n (Short.plus p n (D.Λ a)) (pt A p n) = 0 := by
      unfold Short.log
      rw [LinearMap.sum_apply]
      refine sum_eq_zero fun i _ => ?_
      rw [LinearMap.smul_apply,pow_succ,Module.End.mul_apply,he,map_zero,smul_zero]
    rw [can,Λ_pt] at e
    exact congrArg Prod.snd e

theorem short_onto [Finite A] (h : D.Stops) : Function.Surjective (D.shortOrbit h).W :=
  Finite.injective_iff_surjective.mp (D.shortOrbit h).W_inj

theorem short_bounds [Finite A] (h : D.Stops) : Bounds p m ((D.shortOrbit h).brace (D.short_onto h)).star := by
  let O := D.shortOrbit h
  haveI := D.ne
  refine bounds_of_small D.exponent (n:=n) D.pos ?_
  have ev (a : A) : D.S.Eval 1 (plusP (p-1) (X (O.Ω a))) (aff D.exponent a ((O.brace (D.short_onto h)).star a)) := by
    rw [O.aff_eq (D.short_onto h)]
    change D.S.Eval _ _ (1 + Short.plus p n (D.Λ (O.Ω a)) - 1)
    rw [add_sub_cancel_left]
    exact Short.ev_plus (D.eval_X _)
  let S := D.S.derive (fun a : A => plusP (p-1) (X (O.Ω a))) _ ev
  have lift (l : List (EndZ (Space A p n)))
      (hl : ∀ U ∈ l, U ∈ Set.range fun a => aff D.exponent a ((O.brace (D.short_onto h)).star a)) :
      ∃ w : FreeMonoid A, len w = l.length ∧ S.E w = l.prod := by
    induction l with
    | nil => exact ⟨1,rfl,map_one _⟩
    | cons U l ih =>
      obtain ⟨w,h1,h2⟩ := ih fun V hV => hl V (List.mem_cons_of_mem _ hV)
      obtain ⟨a,ha⟩ := hl U List.mem_cons_self
      refine ⟨FreeMonoid.of a*w,by rw [len_mul,h1,len_letter,List.length_cons]; omega,?_⟩
      rw [map_mul,h2,List.prod_cons,← ha]
      exact congrArg (· * l.prod) (System.derive_letter ev a)
  constructor
  · intro l hl hlen x
    obtain ⟨w,h1,h2⟩ := lift l hl
    rw [← h2]; exact S.image w (by omega) x
  · intro l hl hlen x hx
    obtain ⟨w,h1,h2⟩ := lift l hl
    rw [← h2]; exact S.kill w (by omega) x hx


/-- A pointwise check for agreement of the ordinary and divided exponentials. -/
theorem short_apply {a x : A} {w : Space A p n} (hw : D.Λ a w = (0,x))
    (hz : ∀ i, p ≤ i+1 → Allowed P p m (val p) a x (i+1) 0) : D.shortH a w = D.H a w := by
  have B := D.base
  have hs := D.small a
  have hX := B.eval_X (D.Λ a) hs
  choose Y hY using fun i : ℕ => (B.sys1 (D.Λ a) hs).exists_eval B.two
    ((Adm.X (p:=p) ()).expTerm B.prime (Nat.succ_pos i))
  have e : B.plusV (D.Λ a) = ∑ i ∈ range (2*(m*n)+p), Y i :=
    (B.eval_plus_of (by omega) hX).unique (System.Eval.sum fun i _ => hY i)
  have cut' : (∑ i ∈ range (p-1), Y i) w = B.plusV (D.Λ a) w := by
    rw [e,LinearMap.sum_apply,LinearMap.sum_apply]
    refine sum_subset (range_mono (by omega)) fun i _ hi => ?_
    have hi : p ≤ i+1 := by rw [mem_range] at hi; omega
    obtain ⟨k,y,h3,h4,h5⟩ := hz i hi
    exact term_vec B hs (D.Λ_vec a) (Nat.factorial_pos _) (Nat.succ_pos i)
      ((two_val B (Nat.succ_pos i)).trans (by omega)) (hY i) hw h3 h4 h5
  have e' : Short.plus p n (D.Λ a) = ∑ i ∈ range (p-1), Y i :=
    (Short.ev_plus hX).unique (System.Eval.sum fun i _ => hY i)
  rw [shortH,Short.exp,H,Base.Exp,LinearMap.add_apply,LinearMap.add_apply,e',cut']

end Defined
end
end Flow
