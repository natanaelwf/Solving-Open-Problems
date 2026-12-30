import Flow21123.Sandwich

/-!
# The Baker–Campbell–Hausdorff and commutator formulas

Both are stated for the canonical values on small endomorphisms. The error terms are values of
fixed Lie polynomials in two letters whose denominators are controlled: `p^s` occurs only in
degrees `≥ (p-1)s+1` for the product and `≥ (p-1)s+2` for the commutator.
-/

namespace Flow
noncomputable section
open Finset
open scoped Classical

/-! ## Truncation of a polynomial -/
section low
variable {ι : Type*} {N i : ℕ} {f g : Poly ι}
def low (N : ℕ) (f : Poly ι) : Poly ι := Finsupp.filter (fun w => len w < N) f
lemma low_apply (N : ℕ) (f : Poly ι) (w : FreeMonoid ι) : low N f w = if len w < N then f w else 0 :=
  Finsupp.filter_apply _ _ _
lemma low_eq (N : ℕ) (f : Poly ι) : EqLow N (low N f) f :=
  EqLow.iff.mpr fun w hw => by rw [low_apply,if_pos hw]
lemma low_adm {p : ℕ} (hf : Adm p i f) (N : ℕ) : Adm p i (low N f) := fun w => by
  rw [low_apply]
  split
  · exact hf w
  · exact Or.inl rfl
lemma low_supp (N : ℕ) (f : Poly ι) : Supp (fun w => len w < N) (low N f) := fun w hw => by
  rw [low_apply] at hw
  by_contra h
  exact hw (if_neg h)

/-- A Dynkin congruence becomes an equality after truncation. -/
lemma low_dynkin (h : EqLow N (D f) (Euler f)) : D (low N f) = Euler (low N f) := by
  have hc : EqLow N (D (low N f)) (Euler (low N f)) :=
    ((low_eq N f).D.trans h).trans (low_eq N f).euler.symm
  have hs (T : Op ι) (hT : ∀ w q, Supp (fun v => len v = len w) (T (mon w q))) :
      Supp (fun w => len w < N) (T (low N f)) := by
    refine indSupport (R:=fun a => Supp _ (T a)) (low N f)
      (by dsimp only; rw [map_zero]; exact Supp.zero)
      (fun x y hx hy => by dsimp only; rw [map_add]; exact hx.add hy) fun w hw => ?_
    exact (hT w _).mono fun v hv => by rw [hv]; exact low_supp N f w hw
  have h1 := hs D fun w q => by
    rw [D_mon]; intro v hv
    exact nest_supp w.toList v fun h => hv (by rw [smul_app]; exact mul_eq_zero_of_right _ h)
  have h2 := hs Euler fun w q => by
    rw [Euler_mon]; exact Supp.term (P:=fun v => len v = len w) rfl _
  apply Finsupp.ext
  intro w
  by_cases hw : len w < N
  · exact EqLow.iff.mp hc w hw
  · rw [show (D (low N f)) w = 0 by by_contra h; exact hw (h1 w h),
      show (Euler (low N f)) w = 0 by by_contra h; exact hw (h2 w h)]
end low

variable {ι : Type*} {f g : Poly ι} {N : ℕ}

lemma plus_lin (hf : Hi 1 f) (N : ℕ) : EqLow 2 (plusP (N+1) f) f := by
  unfold EqLow
  rw [plusP,sum_range_succ',term1,add_sub_cancel_right]
  exact Hi.sum fun j _ => ((hf.pow _).mono (by omega)).scale _
lemma log_lin {i : ℕ} (hf : Hi i f) (N : ℕ) : EqLow (2*i) (logP (N+1) f) f := by
  have hp (k : ℕ) : Hi (i*k) (f^k) := by
    induction k with
    | zero => exact Hi.low _
    | succ k ih => rw [pow_succ]; exact ih.mul hf
  unfold EqLow
  rw [logP,sum_range_succ',show logTerm f 0 = f by simp [logTerm],add_sub_cancel_right]
  exact Hi.sum fun j _ => ((hp _).mono (by nlinarith)).scale _

/-! ## The product -/

/-- `exp x · exp y - 1`, written without constant terms. -/
def prodP (N : ℕ) (f g : Poly ι) : Poly ι := plusP N f + plusP N g + plusP N f * plusP N g
lemma prodP_eq (N : ℕ) (f g : Poly ι) : 1 + prodP N f g = expP N f * expP N g := by
  rw [expP_eq,expP_eq,prodP]; noncomm_ring

/-- `(exp x exp y - exp y exp x) exp(-x) exp(-y)`. -/
def comP (N : ℕ) (f g : Poly ι) : Poly ι :=
  br (plusP N f) (plusP N g) * (expP N (-f) * expP N (-g))
lemma comP_eq (hf : Hi 1 f) (hg : Hi 1 g) (N : ℕ) :
    EqLow (N+1) (1 + comP N f g) (expP N f * expP N g * (expP N (-f) * expP N (-g))) := by
  have hc {x : Poly ι} (hx : Hi 1 x) : EqLow (N+1) (expP N x * expP N (-x)) 1 := by
    have := (exp_add N hx hx.neg (Commute.neg_right rfl)).symm
    rwa [add_neg_cancel,expP_zero] at this
  have h1 : EqLow (N+1) (expP N g * expP N f * (expP N (-f) * expP N (-g))) 1 := by
    rw [show expP N g * expP N f * (expP N (-f) * expP N (-g)) =
      expP N g * (expP N f * expP N (-f)) * expP N (-g) by noncomm_ring]
    refine (((EqLow.refl (expP N g)).mul (hc hf)).mul (EqLow.refl _)).trans ?_
    rw [mul_one]; exact hc hg
  have h2 : br (plusP N f) (plusP N g) = expP N f * expP N g - expP N g * expP N f := by
    rw [expP_eq,expP_eq,br]; noncomm_ring
  rw [comP,h2,sub_mul]
  have := (h1.symm.sub (EqLow.refl
    (expP N g * expP N f * (expP N (-f) * expP N (-g))))).add (EqLow.refl (expP N f * expP N g * (expP N (-f) * expP N (-g))))
  refine EqLow.trans ?_ (this.trans (by rw [sub_self,zero_add]))
  rw [show 1 + (expP N f * expP N g * (expP N (-f) * expP N (-g)) -
      expP N g * expP N f * (expP N (-f) * expP N (-g))) =
      1 - expP N g * expP N f * (expP N (-f) * expP N (-g)) +
        expP N f * expP N g * (expP N (-f) * expP N (-g)) by abel]

section formal
variable {p : ℕ}
abbrev x₀ : Poly Bool := X false
abbrev y₀ : Poly Bool := X true

lemma prods_two (N : ℕ) : Prods N (expP (N+1) x₀ * expP (N+1) y₀) := by
  have := Prods.step (N:=N) false 1 (.step true 1 .one)
  simpa only [one_smul,mul_one] using this
lemma prods_four (N : ℕ) : Prods N
    (expP (N+1) x₀ * expP (N+1) y₀ * (expP (N+1) (-x₀) * expP (N+1) (-y₀))) := by
  have := (prods_two N).mul (.step false (-1) (.step true (-1) .one))
  simpa only [neg_smul,one_smul,mul_one] using this

lemma Adm.expP (hp : p.Prime) {f : Poly ι} (hf : Adm p 1 f) (N : ℕ) : Adm p 0 (Flow.expP N f) := by
  rw [expP_eq]; exact Adm.one.add ((hf.plusP hp N).mono (by decide))
lemma Adm.br {i j : ℕ} {f g : Poly ι} (hf : Adm p i f) (hg : Adm p j g) :
    Adm p (i+j) (Flow.br f g) := (hf.mul hg).sub ((hg.mul hf).mono (by omega))
lemma Adm.prodP (hp : p.Prime) {f g : Poly ι} (hf : Adm p 1 f) (hg : Adm p 1 g) (N : ℕ) :
    Adm p 1 (Flow.prodP N f g) :=
  ((hf.plusP hp N).add (hg.plusP hp N)).add (((hf.plusP hp N).mul (hg.plusP hp N)).mono (by decide))
lemma Adm.comP (hp : p.Prime) {f g : Poly ι} (hf : Adm p 1 f) (hg : Adm p 1 g) (N : ℕ) :
    Adm p 2 (Flow.comP N f g) :=
  ((hf.plusP hp N).br (hg.plusP hp N)).mul ((hf.neg.expP hp N).mul (hg.neg.expP hp N))

/-- `log(exp x exp y) = x + y + r`, where `r` is a Lie polynomial without linear part. -/
theorem bch_formal (hp : p.Prime) (N : ℕ) : ∃ r ∈ (LieAdm p 1 2 : AddSubgroup (Poly Bool)),
    EqLow (N+2) (logP (N+1) (prodP (N+1) x₀ y₀)) (x₀+y₀+r) := by
  have hx : Hi 1 x₀ := Hi.letter _
  have hy : Hi 1 y₀ := Hi.letter _
  have hA : Adm p 1 (prodP (N+1) x₀ y₀) := (Adm.X _).prodP hp (Adm.X _) _
  set c := logP (N+1) (prodP (N+1) x₀ y₀) with hc
  have hc1 : Hi 1 c := hA.high.logP _
  have he : EqLow (N+2) (expP (N+1) c) (expP (N+1) x₀ * expP (N+1) y₀) := by
    rw [expP_eq,← prodP_eq]; exact (EqLow.refl 1).add (exp_log hA.high (N+1))
  have hD := low_dynkin (primitive hc1 (prods_two N) he)
  have hlin : EqLow 2 c (x₀+y₀) := by
    refine (log_lin hA.high N).trans ?_
    have h1 : EqLow 2 (plusP (N+1) x₀ * plusP (N+1) y₀) 0 :=
      EqLow.of_hi ((hx.plusP _).mul (hy.plusP _)) (Hi.zero _)
    have := ((plus_lin hx N).add (plus_lin hy N)).add h1
    rwa [add_zero] at this
  refine ⟨low (N+2) c - (x₀+y₀),purity ?_ le_rfl ?_ ?_,?_⟩
  · have e (a : Bool) : Euler (X a : Poly Bool) = X a := by rw [X,Euler_mon]; simp
    rw [map_sub,map_sub,hD,map_add,map_add,D_X,D_X,e,e]
  · exact (low_adm (hA.logP hp le_rfl _) _).sub ((Adm.X _).add (Adm.X _))
  · exact ((low_eq (N+2) c).mono (by omega)).trans hlin
  · rw [add_sub_cancel]; exact (low_eq _ _).symm

/-- `log(exp x exp y exp(-x) exp(-y)) = [x,y] + r` with `r` of degree at least three. -/
theorem com_formal (hp : p.Prime) (N : ℕ) : ∃ r ∈ (LieAdm p 2 3 : AddSubgroup (Poly Bool)),
    EqLow (N+3) (logP (N+2) (comP (N+2) x₀ y₀)) (br x₀ y₀+r) := by
  have hx : Hi 1 x₀ := Hi.letter _
  have hy : Hi 1 y₀ := Hi.letter _
  have hA : Adm p 2 (comP (N+2) x₀ y₀) := (Adm.X _).comP hp (Adm.X _) _
  set c := logP (N+2) (comP (N+2) x₀ y₀) with hc
  have hc1 : Hi 1 c := (hA.high.mono (by decide)).logP _
  have he : EqLow (N+3) (expP (N+2) c)
      (expP (N+2) x₀ * expP (N+2) y₀ * (expP (N+2) (-x₀) * expP (N+2) (-y₀))) := by
    rw [expP_eq]
    exact ((EqLow.refl 1).add (exp_log (hA.high.mono (by decide)) (N+2))).trans (comP_eq hx hy _)
  have hD := low_dynkin (primitive hc1 (prods_four (N+1)) he)
  have hxy : br x₀ y₀ = comb (FreeMonoid.ofList [false,true]) := rfl
  have hlin : EqLow 3 c (br x₀ y₀) := by
    refine ((log_lin hA.high (N+1)).mono (by decide)).trans ?_
    have h1 : EqLow 3 (br (plusP (N+2) x₀) (plusP (N+2) y₀)) (br x₀ y₀) := by
      have a := plus_lin hx (N+1)
      have b := plus_lin hy (N+1)
      unfold EqLow at *
      rw [show br (plusP (N+2) x₀) (plusP (N+2) y₀) - br x₀ y₀ =
        ((plusP (N+2) x₀-x₀)*plusP (N+2) y₀ + x₀*(plusP (N+2) y₀-y₀)) -
        ((plusP (N+2) y₀-y₀)*plusP (N+2) x₀ + y₀*(plusP (N+2) x₀-x₀)) by unfold br; noncomm_ring]
      exact ((a.mul (hy.plusP _)).add ((hx.mul b).mono (by decide))).sub
        ((b.mul (hx.plusP _)).add ((hy.mul a).mono (by decide)))
    have h2 : Hi 1 (expP (N+2) (-x₀) * expP (N+2) (-y₀) - 1) := by
      rw [← prodP_eq,add_sub_cancel_left]
      exact (((hx.neg.plusP _).add (hy.neg.plusP _)).add
        (((hx.neg.plusP _).mul (hy.neg.plusP _)).mono (by decide)))
    have h3 : Hi 2 (br (plusP (N+2) x₀) (plusP (N+2) y₀)) :=
      ((hx.plusP _).mul (hy.plusP _)).sub ((hy.plusP _).mul (hx.plusP _))
    refine EqLow.trans ?_ h1
    unfold EqLow
    rw [comP,show ∀ a b : Poly Bool, a*b-a = a*(b-1) from fun a b => by noncomm_ring]
    exact h3.mul h2
  refine ⟨low (N+3) c - br x₀ y₀,purity ?_ (by decide) ?_ ?_,?_⟩
  · rw [map_sub,map_sub,hD,hxy]
    congr 1
    have e : comb (FreeMonoid.ofList [false,true]) =
        mon (FreeMonoid.ofList [false,true]) 1 - mon (FreeMonoid.ofList [true,false]) 1 := by
      change br x₀ y₀ = _
      rw [br,x₀,y₀,X,X,mon_mul,mon_mul,one_mul]; rfl
    rw [e,map_sub,map_sub,D_mon,D_mon,Euler_mon,Euler_mon,e,one_smul,one_smul]
    have e' : comb (FreeMonoid.ofList [true,false]) =
        mon (FreeMonoid.ofList [true,false]) 1 - mon (FreeMonoid.ofList [false,true]) 1 := by
      change br y₀ x₀ = _
      rw [br,x₀,y₀,X,X,mon_mul,mon_mul,one_mul]; rfl
    rw [e']
    have two (w : FreeMonoid Bool) (h : len w = 2) : mon w (1*(len w:ℚ)) = mon w 1 + mon w 1 := by
      rw [h,← MonoidAlgebra.single_add]; norm_num
    rw [two _ rfl,two _ rfl]; abel
  · exact (low_adm (hA.logP hp (by decide) _) _).sub ((Adm.X _).br (Adm.X _))
  · exact ((low_eq (N+3) c).mono (by omega)).trans hlin
  · rw [add_sub_cancel]; exact (low_eq _ _).symm
end formal

end
end Flow
