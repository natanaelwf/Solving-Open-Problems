import Flow21123.Calculus

/-!
# Division of brackets

If the inner part `ψ` of a nested bracket has value `p^s Q` and at least `m(s+1)-1` brackets are
applied to it, then the value of `p^{-s}[x₁,[…,[x_k,ψ]…]]` is `[x₁,[…,[x_k,Q]…]]`.
-/

namespace Flow
noncomputable section
open Finset
open scoped Classical

namespace System
variable {ι : Type*} {M : Type*} [AddCommGroup M] {p m n : ℕ} {S : System ι M p m n}
variable {i s l r : ℕ} {ψ : Poly ι} {Q : EndZ M}

/-- The letters of a system. -/
abbrev L (S : System ι M p m n) (a : ι) : EndZ M := S.E (FreeMonoid.of a)

lemma eval_nest (S : System ι M p m n) (w : List ι) : S.Eval w.length (nest X w) (nest S.L w) := by
  induction w with
  | nil => exact .zero
  | cons a w ih =>
    by_cases h : w = []
    · subst h; exact S.letter a
    · rw [nest_cons _ _ h,nest_cons _ _ h,List.length_cons]
      exact (((S.letter a).mul ih).weaken (by omega)).sub (ih.mul (S.letter a))

lemma cross_two (hs : l+r = s) (h : S.Eval (m*s) ψ (p^s • Q)) {u v : FreeMonoid ι}
    (hu : m*l ≤ len u) (hv : m*r ≤ len v) :
    S.Eval 0 (((p:ℚ)^s)⁻¹ • (mon u 1*ψ*mon v 1)) (S.E u*Q*S.E v) := by
  have hms : m*s = m*l+m*r := by rw [← hs,Nat.mul_add]
  have hp (k : ℕ) : (p:ℚ)^k ≠ 0 := pow_ne_zero _ (by exact_mod_cast S.prime.ne_zero)
  obtain ⟨T,hT,eT⟩ := (h.weaken (j:=m*r) (by omega)).cross (S.plain (i:=m*r) v hv)
  obtain ⟨T',hT'⟩ := (h.mul (S.plain v le_rfl)).scale (q:=((p:ℚ)^r)⁻¹) (t:=r) (j:=m*l)
    (by rw [mul_inv_cancel₀ (hp r)]; exact one_mem _) (by omega)
  rw [← hT.unique hT'] at hT'
  have e (x : M) : p^l • Q (S.E v x) = T x := by
    obtain ⟨y,hy⟩ := S.deep v r hv x
    rw [eT x y hy,LinearMap.smul_apply,← hy,map_nsmul,← mul_smul,← pow_add,hs]
  obtain ⟨Z,hZ,eZ⟩ := (S.plain (i:=m*l) u hu).cross hT'
  have : Z = S.E u*Q*S.E v := by
    ext x
    exact eZ x _ (e x)
  rw [← this]
  convert hZ using 1
  rw [mul_smul_comm,← mul_smul,← mul_assoc,← hs,pow_add,mul_inv]

/-- A cut with enough letters on both sides exists. -/
lemma exists_split (S : System ι M p m n) {a b : ℕ} (h : m*(s+1) ≤ a+b+1) :
    ∃ l r, l+r = s ∧ m*l ≤ a ∧ m*r ≤ b := by
  have hm := S.pos
  by_cases hb : m*s ≤ b
  · exact ⟨0,s,by omega,by simp,hb⟩
  have h1 : m*(b/m) ≤ b := Nat.mul_div_le b m
  have h2 : b < m*(b/m+1) := by
    have := Nat.lt_mul_div_succ b hm; simpa [Nat.succ_eq_add_one] using this
  have h3 : b/m < s := by
    by_contra hc
    exact hb ((Nat.mul_le_mul_left m (not_lt.mp hc)).trans h1)
  refine ⟨s-b/m,b/m,by omega,?_,h1⟩
  have : m*s = m*(s-b/m)+m*(b/m) := by rw [← Nat.mul_add]; congr 1; omega
  rw [Nat.mul_succ] at h h2
  omega

lemma sandwich_words (h : S.Eval (m*s) ψ (p^s • Q)) (w : List ι) :
    ∀ u v : FreeMonoid ι, m*(s+1) ≤ len u+w.length+len v+1 →
      S.Eval 0 (((p:ℚ)^s)⁻¹ • (mon u 1*adw X w ψ*mon v 1)) (S.E u*adw S.L w Q*S.E v) := by
  induction w with
  | nil =>
    intro u v hl
    obtain ⟨l,r,hs,hu,hv⟩ := S.exists_split (a:=len u) (b:=len v) (s:=s) (by simpa using hl)
    exact cross_two hs h hu hv
  | cons a w ih =>
    intro u v hl
    rw [List.length_cons] at hl
    have h1 := ih (u*FreeMonoid.of a) v (by rw [len_mul,len_letter]; omega)
    have h2 := ih u (FreeMonoid.of a*v) (by rw [len_mul,len_letter]; omega)
    have := h1.sub h2
    rw [← smul_sub] at this
    convert this using 1
    · congr 1
      rw [adw,br,show mon (u*FreeMonoid.of a) (1:ℚ) = mon u 1*X a by rw [X,mon_mul,one_mul],
        show mon (FreeMonoid.of a*v) (1:ℚ) = X a*mon v 1 by rw [X,mon_mul,one_mul]]
      noncomm_ring
    · rw [adw,br,map_mul,map_mul]
      noncomm_ring

/-- Division commutes with sufficiently many outer brackets. -/
theorem sandwich (h : S.Eval (m*s) ψ (p^s • Q)) (w : List ι) (hl : m*(s+1) ≤ w.length+1) :
    S.Eval 0 (((p:ℚ)^s)⁻¹ • adw X w ψ) (adw S.L w Q) := by
  simpa [mon_one_one] using sandwich_words h w 1 1 (by simpa using hl)

/-- A family may kill p-torsion one letter earlier than its image estimate. -/
def Early (S : System ι M p m n) :=
  ∀ w, len w + 1 = m → ∀ x : M, p • x = 0 → S.E w x = 0

def Room (S : System ι M p m n) :=
  3*m ≤ p+1 ∨ (3*m ≤ p+2 ∧ 2 ≤ m ∧ S.Early)

lemma Early.kills {u : FreeMonoid ι} (h : S.Early) (hu : len u + 1 = m*s)
    (x : M) (hx : p^s • x = 0) : S.E u x = 0 := by
  cases s with
  | zero => simp at hu
  | succ s =>
    rw [Nat.mul_succ] at hu
    obtain ⟨a,b,rfl,ha⟩ := cut u (m-1) (by have := S.pos; omega)
    rw [len_mul] at hu
    rw [map_mul,Module.End.mul_apply]
    apply h a (by have := S.pos; omega)
    rw [← map_nsmul]
    refine S.kills b s (by have := S.pos; omega) _ ?_
    rwa [← mul_smul,← pow_succ]

/-- At the extra cut the right polynomial has a spare letter. -/
lemma early_cross {u : FreeMonoid ι} {g : Poly ι} {V : EndZ M}
    (h : S.Early) (hu : len u + 1 = m*s) (hg : S.Eval (m*s+1) g V) :
    ∃ T, S.Eval 0 (((p:ℚ)^s)⁻¹ • (mon u 1*g)) T ∧
      ∀ x y, p^s • y = V x → T x = S.E u y := by
  have hp : (p:ℚ)^s ≠ 0 := pow_ne_zero _ (by exact_mod_cast S.prime.ne_zero)
  have key : ∃ T, S.Eval 0 (((p:ℚ)^s)⁻¹ • (mon u 1*g)) T ∧
      ∀ x, ∃ y, p^s • y = V x ∧ T x = S.E u y := by
    induction hg with
    | zero => exact ⟨0,by rw [mul_zero,smul_zero]; exact .zero,fun x => ⟨0,by simp⟩⟩
    | add _ _ a b =>
      obtain ⟨T,hT,eT⟩ := a
      obtain ⟨T',hT',eT'⟩ := b
      refine ⟨T+T',by rw [mul_add,smul_add]; exact hT.add hT',fun x => ?_⟩
      obtain ⟨y,h1,h2⟩ := eT x
      obtain ⟨z,h3,h4⟩ := eT' x
      exact ⟨y+z,by rw [smul_add,h1,h3]; rfl,by rw [LinearMap.add_apply,h2,h4,map_add]⟩
    | @term v q V hv =>
      obtain ⟨b,d,hb,hr,rfl⟩ := hv
      refine ⟨d • S.divW (u*v) (s+b),?_,fun x => ?_⟩
      · rw [mon_mul,one_mul,smul_mon]
        refine .term ⟨s+b,d,by rw [len_mul,Nat.mul_add]; omega,?_,rfl⟩
        rw [pow_add,show (p:ℚ)^s*p^b*(((p:ℚ)^s)⁻¹*q) = p^b*q by field_simp]
        exact hr
      obtain ⟨a,c,rfl,ha⟩ := cut v 1 (by omega)
      rw [len_mul] at hb
      have hc : 2*(m*b)+m*s ≤ len c := by omega
      obtain ⟨y,hy,hz⟩ := S.split (a:=0) (u:=u*a) (v:=c) (s:=s)
        (by rw [len_mul]; simp; omega) hc x
      have ev : S.divW (a*c) b = S.E a * S.divW c b := by
        simpa using S.product (u:=a) (v:=c) (s:=0) (t:=b) (by simp) (by omega)
      simp only [zero_add,div_zero,map_mul,Module.End.mul_apply] at hz
      exact ⟨d • S.E a y,by rw [smul_comm,← map_nsmul,hy,ev]; rfl,by
        rw [← mul_assoc,LinearMap.smul_apply,hz,map_zsmul]⟩
  obtain ⟨T,hT,eT⟩ := key
  refine ⟨T,hT,fun x y hy => ?_⟩
  obtain ⟨z,hz,e⟩ := eT x
  rw [e,← sub_eq_zero,← map_sub]
  exact h.kills hu _ (by rw [smul_sub,hz,hy,sub_self])

lemma cross_extra (h : S.Eval (m*s) ψ (p^s • Q)) (hE : S.Early) (hm : 2 ≤ m)
    {u v : FreeMonoid ι} (hl : m*(s+1) ≤ len u + len v + 2) :
    S.Eval 0 (((p:ℚ)^s)⁻¹ • (mon u 1*ψ*mon v 1)) (S.E u*Q*S.E v) := by
  obtain ⟨l,r,hs,hu,hv⟩ := S.exists_split (a:=len u+1) (b:=len v) (s:=s) (by omega)
  by_cases hc : m*l ≤ len u
  · exact cross_two hs h hc hv
  have hms : m*s = m*l+m*r := by rw [← hs,Nat.mul_add]
  rw [Nat.mul_succ] at hl
  have hp (k : ℕ) : (p:ℚ)^k ≠ 0 := pow_ne_zero _ (by exact_mod_cast S.prime.ne_zero)
  obtain ⟨T,hT,eT⟩ := (h.weaken (j:=m*r) (by omega)).cross (S.plain (i:=m*r) v hv)
  obtain ⟨T',hT'⟩ := (h.mul (S.plain v le_rfl)).scale (q:=((p:ℚ)^r)⁻¹) (t:=r) (j:=m*l+1)
    (by rw [mul_inv_cancel₀ (hp r)]; exact one_mem _) (by omega)
  rw [← hT.unique hT'] at hT'
  have e (x : M) : p^l • Q (S.E v x) = T x := by
    obtain ⟨y,hy⟩ := S.deep v r hv x
    rw [eT x y hy,LinearMap.smul_apply,← hy,map_nsmul,← mul_smul,← pow_add,hs]
  obtain ⟨Z,hZ,eZ⟩ := early_cross (s:=l) (u:=u) hE (by omega) hT'
  have : Z = S.E u*Q*S.E v := by
    ext x
    exact eZ x _ (e x)
  rw [← this]
  convert hZ using 1
  rw [mul_smul_comm,← mul_smul,← mul_assoc,← hs,pow_add,mul_inv]

lemma extra_words (h : S.Eval (m*s) ψ (p^s • Q)) (hE : S.Early) (hm : 2 ≤ m) (w : List ι) :
    ∀ u v : FreeMonoid ι, m*(s+1) ≤ len u+w.length+len v+2 →
      S.Eval 0 (((p:ℚ)^s)⁻¹ • (mon u 1*adw X w ψ*mon v 1)) (S.E u*adw S.L w Q*S.E v) := by
  induction w with
  | nil =>
    intro u v hl
    exact cross_extra h hE hm (by simpa using hl)
  | cons a w ih =>
    intro u v hl
    rw [List.length_cons] at hl
    have h1 := ih (u*FreeMonoid.of a) v (by rw [len_mul,len_letter]; omega)
    have h2 := ih u (FreeMonoid.of a*v) (by rw [len_mul,len_letter]; omega)
    have := h1.sub h2
    rw [← smul_sub] at this
    convert this using 1
    · congr 1
      rw [adw,br,show mon (u*FreeMonoid.of a) (1:ℚ) = mon u 1*X a by rw [X,mon_mul,one_mul],
        show mon (FreeMonoid.of a*v) (1:ℚ) = X a*mon v 1 by rw [X,mon_mul,one_mul]]
      noncomm_ring
    · rw [adw,br,map_mul,map_mul]
      noncomm_ring

/-- Division commutes with sufficiently many outer brackets. -/
theorem extra (h : S.Eval (m*s) ψ (p^s • Q)) (hE : S.Early) (hm : 2 ≤ m) (w : List ι) (hl : m*(s+1) ≤ w.length+2) :
    S.Eval 0 (((p:ℚ)^s)⁻¹ • adw X w ψ) (adw S.L w Q) := by
  simpa [mon_one_one] using extra_words h hE hm w 1 1 (by simpa using hl)


theorem Room.sandwich (room : S.Room) (ht : 2*m ≤ p-1) (hs : 1 ≤ s)
    (h : S.Eval (m*s) ψ (p^s • Q)) (w : List ι) (hl : (p-1)*s+1 ≤ w.length+m*s) :
    S.Eval 0 (((p:ℚ)^s)⁻¹ • adw X w ψ) (adw S.L w Q) := by
  have hh := Nat.mul_le_mul_right (s-1) ht
  rw [Nat.mul_sub,Nat.mul_sub,mul_one,mul_one,mul_assoc] at hh
  have h1 := Nat.le_mul_of_pos_right (p-1) hs
  have h2 := Nat.le_mul_of_pos_right m hs
  rcases room with h3|⟨h3,hm,hE⟩
  · exact System.sandwich h w (by rw [Nat.mul_succ]; omega)
  · exact extra h hE hm w (by rw [Nat.mul_succ]; omega)

/-- The affine operators stop in time for a zero right factor at the
first divided degree. The extra letter on the left is saved by Early. -/
def Ends (S : System ι M p m n) : Prop :=
  S.Early ∧ ∀ v, p+1 ≤ len v + m → ∀ x, S.E v x = 0

def Fits (S : System ι M p m n) : Prop := S.Room ∨ S.Ends

lemma Ends.divided (h : S.Ends) (ht : 2*m ≤ p-1) (hs : 1 ≤ s)
    {w : FreeMonoid ι} (hw : (p-1)*s+1 ≤ len w) :
    S.Eval 0 (((p:ℚ)^s)⁻¹ • comb w) 0 := by
  have hp := S.prime.two_le
  have hm := S.pos
  have ha := Nat.mul_le_mul_right s ht
  rw [mul_assoc] at ha
  have hb := Nat.mul_le_mul_right (s-1) ht
  rw [Nat.mul_sub,Nat.mul_sub,mul_one,mul_one,mul_assoc] at hb
  have hpos := Nat.mul_pos hm hs
  have h1 := Nat.le_mul_of_pos_right (p-1) hs
  have h2 := Nat.le_mul_of_pos_right m hs
  refine indSupport (R:=fun a => S.Eval 0 (((p:ℚ)^s)⁻¹ • a) 0) (comb w)
    (by dsimp only; rw [smul_zero]; exact .zero) (fun f g a b => by
      dsimp only at a b ⊢; rw [smul_add]; simpa only [add_zero] using a.add b) fun v hv => ?_
  have he : len v = len w := nest_supp w.toList v hv
  obtain ⟨t,hl,hq⟩ := (nest_adm (p:=p) w.toList v).resolve_left hv
  change (p-1)*t+len w ≤ len v at hl
  have ht0 : t = 0 := by
    by_contra! hne
    have := Nat.mul_pos (by omega : 0 < p-1) (Nat.pos_of_ne_zero hne)
    omega
  change (p:ℚ)^t * comb w v ∈ Zp p at hq
  rw [ht0,pow_zero,one_mul] at hq
  obtain ⟨a,b,rfl,ha'⟩ := cut v (m*s-1) (by omega)
  rw [len_mul] at he
  obtain ⟨U,hU,eU⟩ := early_cross (s:=s) (u:=a) h.1 (by omega)
    (S.plain (i:=m*s+1) b (by omega))
  have hz : U = 0 := by
    apply LinearMap.ext
    intro x
    rw [eU x 0 (by rw [h.2 b (by omega) x,smul_zero]),map_zero]; rfl
  rw [hz,mon_mul,one_mul] at hU
  obtain ⟨c,hc⟩ := Res.exists_of hq n
  have hv' := hU.smul_res hc
  rw [smul_zero,smul_comm,smul_mon,mul_one] at hv'
  exact hv'


end System

/-! ## Brackets of evaluated families -/

variable {ι κ : Type*} {p i j l l' b : ℕ}

/-- Renaming letters. -/
lemma LieAdm.rename (σ : κ → ι) {f : Poly κ} (hf : f ∈ LieAdm p i l) :
    subst (fun a => X (σ a)) f ∈ LieAdm p i l := by
  refine closure_map (subst fun a => X (σ a)).toRingHom.toAddMonoidHom ?_ hf
  rintro _ ⟨w,q,s,h1,h2,h3,rfl⟩
  have e (l : List κ) : nest (fun a => X (σ a) : κ → Poly ι) l = nest X (l.map σ) := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      by_cases h : l = []
      · subst h; rfl
      · rw [nest_cons _ _ h,List.map_cons,nest_cons _ _ (by simpa using h),ih]
  have e' : subst (fun a => X (σ a)) (comb w) = comb (FreeMonoid.ofList (w.toList.map σ)) := by
    rw [comb,← AlgHom.coe_toRingHom,map_nest]
    simp only [AlgHom.coe_toRingHom,subst_X]
    exact e _
  change subst (fun a => X (σ a)) (q • comb w) ∈ _
  rw [map_smul,e']
  exact LieAdm.gen (s:=s) (by simpa [len] using h1) (by simpa [len] using h2) h3

/-- In a two-letter Lie polynomial without linear terms both letters occur in every bracket. If
the second one is replaced by a Lie polynomial of weight `b`, the weight grows accordingly. -/
lemma LieAdm.subst_two {σ : Bool → Poly ι} (h0 : σ false ∈ LieAdm p 1 1) (hb : 1 ≤ b)
    (hl' : 1 ≤ l') (h1 : σ true ∈ LieAdm p b l') {r : Poly Bool} (hi : 1 ≤ i) (h2 : 2 ≤ j)
    (hr : r ∈ LieAdm p i j) : subst σ r ∈ LieAdm p (i-1+b) (j-1+l') := by
  have hσ (a : Bool) : σ a ∈ LieAdm p 1 1 := by
    cases a
    · exact h0
    · exact LieAdm.mono hb hl' h1
  have all (w : List Bool) (hw : w ≠ []) : nest σ w ∈ LieAdm p w.length w.length := by
    induction w with
    | nil => exact absurd rfl hw
    | cons a w ih =>
      by_cases h : w = []
      · subst h; exact hσ a
      · have hp := List.length_pos_of_ne_nil h
        rw [nest_cons _ _ h,List.length_cons,add_comm w.length]
        exact LieAdm.bracket (hσ a) (ih h) le_rfl hp
  have key (w : List Bool) (hw : true ∈ w) :
      nest σ w ∈ LieAdm p (w.length-1+b) (w.length-1+l') := by
    induction w with
    | nil => simp at hw
    | cons a w ih =>
      by_cases h : w = []
      · subst h
        obtain rfl : true = a := by simpa using hw
        simpa using h1
      have hp := List.length_pos_of_ne_nil h
      rw [nest_cons _ _ h,List.length_cons]
      cases a with
      | true =>
        have := LieAdm.bracket h1 (all w h) hb hp
        exact LieAdm.mono (by omega) (by omega) this
      | false =>
        have := LieAdm.bracket h0 (ih (by simpa using hw)) le_rfl (by omega)
        exact LieAdm.mono (by omega) (by omega) this
  refine closure_map (subst σ).toRingHom.toAddMonoidHom ?_ hr
  rintro _ ⟨w,q,s,h3,h4,h5,rfl⟩
  change subst σ (q • nest X w.toList) ∈ _
  rw [map_smul,← AlgHom.coe_toRingHom,map_nest]
  simp only [AlgHom.coe_toRingHom,subst_X]
  have hl : w.toList.length = len w := rfl
  by_cases hw : true ∈ w.toList
  · exact LieAdm.scale (LieAdm.mono le_rfl (by omega) (key _ hw)) h5 (by omega)
  · have : w.toList = List.replicate (len w-2+2) false := by
      rw [List.eq_replicate_iff]
      refine ⟨by change len w = _; omega,fun a ha => ?_⟩
      cases a
      · rfl
      · exact absurd ha hw
    change q • nest σ w.toList ∈ _
    rw [this,nest_replicate,smul_zero]; exact zero_mem _

end
end Flow
