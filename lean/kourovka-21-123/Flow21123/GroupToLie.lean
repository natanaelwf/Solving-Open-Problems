import Flow21123.LieToGroup

/-!
# From saturated groups of operators to Lie rings

`GroupFamily p m ρ`: the operators `ρ g - 1`, for `g` in a group `Γ`, satisfy the two estimates,
and `ρ g` is a `p^s`-th power in the image as soon as `ρ g - 1` has values in `p^s M`. For such a
family the logarithms form an additive group closed under commutators. This is the converse of
`Base.exp_closed`.
-/

namespace Flow
noncomputable section
open Finset
open scoped Classical

variable {M : Type*} [AddCommGroup M] {p m n : ℕ} {Γ : Type*} [Group Γ]

structure GroupFamily (p m : ℕ) (ρ : Γ →* EndZ M) : Prop where
  small : SmallSet p m (Set.range fun g => ρ g - 1)
  root : ∀ (g : Γ) (s : ℕ), (∀ x, ∃ y, p^s • y = (ρ g - 1) x) → ∃ h : Γ, ρ g = ρ h ^ p^s

namespace GroupFamily
variable (B : Base M p m n) {ρ : Γ →* EndZ M} (G : GroupFamily p m ρ)

def sys0 (B : Base M p m n) (G : GroupFamily p m ρ) : System Γ M p m n :=
  B.sys G.small (fun g => ρ g - 1) fun g => ⟨g,rfl⟩

include B G in
lemma small_one (g : Γ) : Small p m (ρ g - 1) :=
  Base.small_of_eval (B.eval_letter G.small (fun g => ρ g - 1) (fun g => ⟨g,rfl⟩) g)

/-- The logarithm of `ρ g`. -/
def lg (B : Base M p m n) (ρ : Γ →* EndZ M) (g : Γ) : EndZ M := B.logV (ρ g - 1)

/-- The system whose letters are the logarithms. -/
def sys (B : Base M p m n) (G : GroupFamily p m ρ) : System Γ M p m n :=
  (G.sys0 B).derive (fun g => logP (top m n) (X g)) (lg B ρ) fun g =>
    B.eval_log (B.eval_letter G.small (fun g => ρ g - 1) (fun g => ⟨g,rfl⟩) g)

@[simp] lemma sys_L (g : Γ) : (G.sys B).L g = lg B ρ g := System.derive_letter _ _
lemma eval_X (g : Γ) : (G.sys B).Eval 1 (X g) (lg B ρ g) := by
  rw [← sys_L B G g]; exact (G.sys B).letter g

include G in
lemma small_lg (g : Γ) : Small p m (lg B ρ g) := B.small_log (G.small_one B g)
include G in
lemma Exp_lg (g : Γ) : B.Exp (lg B ρ g) = ρ g := by
  rw [lg,B.Exp_log (G.small_one B g)]; abel
lemma lg_one : lg B ρ 1 = 0 := by rw [lg,map_one,sub_self,B.log_zero]
include G in
lemma Exp_neg_lg (g : Γ) : B.Exp (-lg B ρ g) = ρ g⁻¹ := by
  have h1 : ρ g⁻¹ * ρ g = 1 := by rw [← map_mul,inv_mul_cancel,map_one]
  have h2 := B.Exp_neg (G.small_lg B g)
  rw [G.Exp_lg B g] at h2
  calc B.Exp (-lg B ρ g) = (ρ g⁻¹ * ρ g) * B.Exp (-lg B ρ g) := by rw [h1,one_mul]
    _ = ρ g⁻¹ := by rw [mul_assoc,h2,mul_one]
include G in
lemma lg_pow {g h : Γ} {k : ℕ} (e : ρ g = ρ h ^ k) : lg B ρ g = k • lg B ρ h := by
  have hs := B.small_nsmul (G.small_lg B h) k
  rw [← B.log_Exp hs,B.Exp_nsmul (G.small_lg B h),G.Exp_lg B h,← e,lg]

/-- Integral combinations of at least `k`-fold brackets of logarithms. -/
def Span (B : Base M p m n) (ρ : Γ →* EndZ M) (k : ℕ) : AddSubgroup (EndZ M) :=
  AddSubgroup.closure {U | ∃ w : List Γ, k ≤ w.length ∧ U = nest (lg B ρ) w}

lemma eval_word (w : FreeMonoid Γ) : (G.sys B).Eval (len w) (comb w) (nest (lg B ρ) w.toList) := by
  have := (G.sys B).eval_nest w.toList
  rwa [show (G.sys B).L = lg B ρ from funext (sys_L B G)] at this

/-- A bracket of logarithms is the logarithm of the iterated group commutator, up to a Lie
polynomial of the same weight and larger degree. -/
lemma leading (k : ℕ) (hk : 1 ≤ k) : ∀ w : FreeMonoid Γ, len w = k →
    ∃ (c : Γ) (r : Poly Γ), r ∈ LieAdm p k (k+1) ∧ (G.sys B).Eval 0 (comb w - r) (lg B ρ c) := by
  obtain ⟨r₀,hr₀,hcom⟩ := B.commutator
  induction k, hk using Nat.le_induction with
  | base =>
    intro w hw
    obtain ⟨g,hg⟩ := List.length_eq_one_iff.mp hw
    refine ⟨g,0,zero_mem _,?_⟩
    rw [sub_zero,comb,hg]
    exact (G.eval_X B g).weaken (Nat.zero_le _)
  | succ k hk ih =>
    intro w hw
    obtain ⟨g,v,hv⟩ : ∃ g v, w.toList = g :: v := List.exists_cons_of_length_eq_add_one hw
    have hvl : v.length = k := by
      have : w.toList.length = k+1 := hw
      rw [hv] at this; simpa using this
    have hv0 : v ≠ [] := by rintro rfl; simp at hvl; omega
    obtain ⟨c,r,hr,he⟩ := ih (FreeMonoid.ofList v) hvl
    let φ := comb (FreeMonoid.ofList v) - r
    have hφ : φ ∈ LieAdm p k k := sub_mem
      (LieAdm.word (by rw [len_ofList,hvl]) (by rw [len_ofList,hvl])) (LieAdm.mono le_rfl (by omega) hr)
    have hφ1 : (G.sys B).Eval 1 φ (lg B ρ c) := he.raise B.two ((LieAdm.adm hφ).mono hk)
    have h1 := hcom (G.eval_X B g) hφ1
    rw [G.Exp_lg B,G.Exp_lg B,G.Exp_neg_lg B,G.Exp_neg_lg B,← map_mul,← map_mul,← map_mul] at h1
    let σ : Bool → Poly Γ := fun b => if b then φ else X g
    have hs : subst σ r₀ ∈ LieAdm p (k+1) (k+1+1) := by
      have := LieAdm.subst_two (σ:=σ) (b:=k) (l':=k) (i:=2) (j:=3) (LieAdm.letter g) hk hk hφ
        (by decide) (by decide) hr₀
      exact LieAdm.mono (by omega) (by omega) this
    refine ⟨g*c*(g⁻¹*c⁻¹),br (X g) r - subst σ r₀,sub_mem ?_ hs,?_⟩
    · exact LieAdm.mono (by omega) (by omega) (LieAdm.bracket (LieAdm.letter g) hr le_rfl hk)
    · have e : comb w - (br (X g) r - subst σ r₀) = br (X g) φ + subst σ r₀ := by
        rw [comb,hv,nest_cons _ _ hv0]
        change br (X g) (comb (FreeMonoid.ofList v)) - _ = _
        simp only [φ,br_sub]; abel
      rw [e]; exact h1

/-- Divided brackets are integral combinations of longer brackets. -/
lemma divided (hrm : (G.sys B).Fits ∨ n = 1) (d : ℕ) : ∀ (w : FreeMonoid Γ) (s i : ℕ), 2*(m*n) ≤ len w+d → 1 ≤ s → 1 ≤ i →
    (p-1)*s+i ≤ len w → ∃ U ∈ Span B ρ (i+1), (G.sys B).Eval 0 (((p:ℚ)^s)⁻¹ • comb w) U := by
  have hp (k : ℕ) : (p:ℚ)^k ≠ 0 := pow_ne_zero _ (by exact_mod_cast B.prime.ne_zero)
  -- On an elementary additive group all terms with denominators vanish by length.
  by_cases hn : n = 1
  · intro w s i _ hs hi hl
    have := Nat.le_mul_of_pos_right (p-1) hs
    have := B.two
    have hw : 2*(m*n) ≤ len w := by rw [hn,mul_one]; omega
    obtain ⟨U,hU⟩ := (G.sys B).exists_eval B.two (LieAdm.adm (LieAdm.gen (i:=0) (l:=0) (w:=w)
      (q:=((p:ℚ)^s)⁻¹) (s:=s) (by omega) (Nat.zero_le _)
      (by rw [mul_inv_cancel₀ (hp s)]; exact one_mem _)))
    have : U = 0 := System.vanish hU (((nest_hi w.toList).mono (by simpa using hw)).scale _)
    exact ⟨U,this ▸ zero_mem _,hU⟩
  by_cases hE : (G.sys B).Ends
  · intro w s i _ hs hi hl
    exact ⟨0,zero_mem _,hE.divided B.two hs (by omega)⟩
  have hrm := (hrm.resolve_right hn).resolve_right hE
  induction d with
  | zero =>
    intro w s i hw _ _ hl
    obtain ⟨U,hU⟩ := (G.sys B).exists_eval B.two (LieAdm.adm (LieAdm.gen (i:=0) (l:=0) (w:=w)
      (q:=((p:ℚ)^s)⁻¹) (s:=s) (by omega) (Nat.zero_le _)
      (by rw [mul_inv_cancel₀ (hp s)]; exact one_mem _)))
    have : U = 0 := System.vanish hU (((nest_hi w.toList).mono (by simpa using hw)).scale _)
    exact ⟨U,this ▸ zero_mem _,hU⟩
  | succ d ih =>
    intro w s i hw hs hi hl
    have hm := B.two
    have hpos : 0 < m*s := Nat.mul_pos B.pos hs
    have hms := Nat.mul_le_mul_right s hm
    rw [mul_assoc] at hms
    obtain ⟨u,v,rfl,hu⟩ := cut w (len w-m*s) (by omega)
    rw [len_mul] at hw hl hu
    have hv : len v = m*s := by omega
    have hv0 : v.toList ≠ [] := by
      intro h0; have : len v = 0 := by rw [len,h0]; rfl
      omega
    have hlu : u.toList.length = len u := rfl
    obtain ⟨c,r,hr,he⟩ := G.leading B (m*s) hpos v hv
    have hψ : comb v - r ∈ LieAdm p (m*s) (m*s) :=
      sub_mem (LieAdm.word hv.ge hv.ge) (LieAdm.mono le_rfl (by omega) hr)
    have he' := he.raise B.two (LieAdm.adm hψ)
    -- the group commutator is a `p^s`-th power
    obtain ⟨h,hh⟩ := G.root c s fun x => by
      obtain ⟨Z,hZ,-⟩ := B.plus_factor (G.small_lg B c)
      have e : ρ c - 1 = Z * lg B ρ c := by
        rw [← hZ,← G.Exp_lg B c,Base.Exp,add_sub_cancel_left]
      obtain ⟨y,hy⟩ := he'.deep x
      exact ⟨Z y,by rw [e,Module.End.mul_apply,← hy,map_nsmul]⟩
    rw [G.lg_pow B hh] at he'
    have h1 := hrm.sandwich B.two hs he' u.toList (by rw [hlu]; omega)
    -- the principal part is an integral bracket with letters `u` and `h`
    have e1 : adw (G.sys B).L u.toList (lg B ρ h) = nest (lg B ρ) (u.toList ++ [h]) := by
      rw [nest_append _ _ (by simp),show (G.sys B).L = lg B ρ from funext (sys_L B G)]; rfl
    have m1 : adw (G.sys B).L u.toList (lg B ρ h) ∈ Span B ρ (i+1) := by
      rw [e1]
      refine AddSubgroup.subset_closure ⟨_,?_,rfl⟩
      rw [List.length_append,hlu,List.length_singleton]; omega
    -- the remainder consists of longer brackets
    have h2 : ∃ U ∈ Span B ρ (i+1), (G.sys B).Eval 0 (((p:ℚ)^s)⁻¹ • adw X u.toList r) U := by
      clear he he' h1 hψ
      induction hr using AddSubgroup.closure_induction with
      | zero => exact ⟨0,zero_mem _,by rw [adw_zero,smul_zero]; exact .zero⟩
      | add _ _ _ _ a b =>
        obtain ⟨U,hU,hU'⟩ := a
        obtain ⟨V,hV,hV'⟩ := b
        exact ⟨_,add_mem hU hV,by rw [adw_add,smul_add]; exact hU'.add hV'⟩
      | neg x _ a =>
        obtain ⟨U,hU,hU'⟩ := a
        refine ⟨_,neg_mem hU,?_⟩
        rw [show adw X u.toList (-x) = - adw X u.toList x by
          have := adw_smul X u.toList (-1) x; simpa using this,smul_neg]
        exact hU'.neg
      | mem f hf =>
        obtain ⟨w',q,t,h3,h4,h5,rfl⟩ := hf
        have hw0 : w'.toList ≠ [] := by
          intro h0; have : len w' = 0 := by rw [len,h0]; rfl
          omega
        obtain ⟨U,hU,hU'⟩ := ih (u*w') (s+t) i (by rw [len_mul]; omega) (by omega) hi
          (by rw [len_mul,Nat.mul_add]; omega)
        obtain ⟨V,hV,hV'⟩ := hU'.smul_mem hU h5
        refine ⟨V,hV,?_⟩
        convert hV' using 1
        rw [adw_smul,show comb (u*w') = adw X u.toList (comb w') from nest_append X _ hw0,
          ← mul_smul,← mul_smul]
        congr 1
        have := hp s
        have := hp t
        rw [pow_add]; field_simp
    obtain ⟨U,hU,hU'⟩ := h2
    refine ⟨_,add_mem m1 hU,?_⟩
    convert h1.add hU' using 1
    rw [← smul_add,← adw_add,sub_add_cancel]
    congr 1
    exact nest_append X _ hv0

/-- Values of admissible Lie polynomials of weight `i` and degree `> i`. -/
lemma value_mem (hrm : (G.sys B).Fits ∨ n = 1) {f : Poly Γ} {i : ℕ} (hi : 1 ≤ i) (hf : f ∈ LieAdm p i (i+1)) :
    ∃ U ∈ Span B ρ (i+1), (G.sys B).Eval 0 f U := by
  have hp (k : ℕ) : (p:ℚ)^k ≠ 0 := pow_ne_zero _ (by exact_mod_cast B.prime.ne_zero)
  induction hf using AddSubgroup.closure_induction with
  | zero => exact ⟨0,zero_mem _,.zero⟩
  | add _ _ _ _ a b =>
    obtain ⟨U,hU,hU'⟩ := a
    obtain ⟨V,hV,hV'⟩ := b
    exact ⟨_,add_mem hU hV,hU'.add hV'⟩
  | neg _ _ a =>
    obtain ⟨U,hU,hU'⟩ := a
    exact ⟨_,neg_mem hU,hU'.neg⟩
  | mem f hf =>
    obtain ⟨w,q,s,h1,h2,h3,rfl⟩ := hf
    rcases Nat.eq_zero_or_pos s with rfl|hs
    · exact ((G.eval_word B w).weaken (Nat.zero_le _)).smul_mem
        (AddSubgroup.subset_closure ⟨_,h2,rfl⟩) (by simpa using h3)
    · obtain ⟨U,hU,hU'⟩ := G.divided B hrm (2*(m*n)) w s i (by omega) hs hi h1
      obtain ⟨V,hV,hV'⟩ := hU'.smul_mem hU h3
      refine ⟨V,hV,?_⟩
      have := hp s
      rwa [← mul_smul,show (p:ℚ)^s*q*((p:ℚ)^s)⁻¹ = q by field_simp] at hV'

include G in
/-- Adding brackets of logarithms does not leave the set of logarithms. -/
lemma absorb (hrm : (G.sys B).Fits ∨ n = 1) (d : ℕ) : ∀ k, 1 ≤ k → 2*(m*n) ≤ k+d → ∀ D ∈ Span B ρ k, ∀ g : Γ,
    ∃ h, lg B ρ g + D = lg B ρ h := by
  obtain ⟨r₀,hr₀,hbch⟩ := B.bch
  induction d with
  | zero =>
    intro k _ hk D hD g
    have : Span B ρ k ≤ ⊥ := by
      refine (AddSubgroup.closure_le _).mpr ?_
      rintro _ ⟨w,hw,rfl⟩
      exact System.vanish ((G.eval_word B (FreeMonoid.ofList w)).weaken (Nat.zero_le _))
        ((nest_hi w).mono (by omega))
    have hD0 : D = 0 := by simpa using this hD
    exact ⟨g,by rw [hD0,add_zero]⟩
  | succ d ih =>
    intro k hk hd D hD
    have step := ih (k+1) (by omega) (by omega)
    induction hD using AddSubgroup.closure_induction with
    | zero => exact fun g => ⟨g,add_zero _⟩
    | add x y _ _ a b =>
      intro g
      obtain ⟨h,hh⟩ := a g
      obtain ⟨h',hh'⟩ := b h
      exact ⟨h',by rw [← add_assoc,hh,hh']⟩
    | neg x _ a =>
      have it (j : ℕ) : ∀ g, ∃ h, lg B ρ g + j • x = lg B ρ h := by
        induction j with
        | zero => exact fun g => ⟨g,by rw [zero_smul,add_zero]⟩
        | succ j ih =>
          intro g
          obtain ⟨h,hh⟩ := ih g
          obtain ⟨h',hh'⟩ := a h
          exact ⟨h',by rw [succ_nsmul,← add_assoc,hh,hh']⟩
      intro g
      have hx : -x = (p^n-1) • x := by
        have h0 : p^n • x = 0 := (G.sys B).exponentE x
        have h1 : 1 ≤ p^n := Nat.one_le_pow _ _ B.prime.pos
        rw [← Nat.sub_add_cancel h1,add_smul,one_smul] at h0
        exact (eq_neg_of_add_eq_zero_left h0).symm
      rw [hx]; exact it _ g
    | mem x hx =>
      obtain ⟨w,hw,rfl⟩ := hx
      intro g
      by_cases hl : k+1 ≤ w.length
      · exact step _ (AddSubgroup.subset_closure ⟨w,hl,rfl⟩) g
      have hwk : w.length = k := by omega
      obtain ⟨c,r,hr,he⟩ := G.leading B k hk (FreeMonoid.ofList w) hwk
      let φ := comb (FreeMonoid.ofList w) - r
      have hφ : φ ∈ LieAdm p k k := sub_mem
        (LieAdm.word (by rw [len_ofList,hwk]) (by rw [len_ofList,hwk]))
        (LieAdm.mono le_rfl (by omega) hr)
      have hφ1 : (G.sys B).Eval 1 φ (lg B ρ c) := he.raise B.two ((LieAdm.adm hφ).mono hk)
      obtain ⟨R,hR,eR⟩ := hbch (G.eval_X B g) hφ1
      rw [G.Exp_lg B,G.Exp_lg B,← map_mul] at eR
      obtain ⟨R₁,hR₁,hR₁'⟩ := G.value_mem B hrm hk hr
      have hs : subst (fun b : Bool => if b then φ else X g) r₀ ∈ LieAdm p k (k+1) := by
        have := LieAdm.subst_two (σ:=fun b : Bool => if b then φ else X g) (b:=k) (l':=k) (i:=1)
          (j:=2) (LieAdm.letter g) hk hk hφ le_rfl le_rfl hr₀
        exact LieAdm.mono (by omega) (by omega) this
      obtain ⟨R₂,hR₂,hR₂'⟩ := G.value_mem B hrm hk hs
      have e₂ : R = R₂ := hR.unique hR₂'
      have e₁ : nest (lg B ρ) w = lg B ρ c + R₁ := by
        refine ((G.eval_word B (FreeMonoid.ofList w)).weaken (Nat.zero_le _)).unique (j:=0) ?_
        have := (he.add hR₁')
        rwa [sub_add_cancel] at this
      obtain ⟨h,hh⟩ := step (R₁-R₂) (sub_mem hR₁ hR₂) (g*c)
      refine ⟨h,?_⟩
      rw [← hh,e₁,show lg B ρ (g*c) = _ from eR,e₂]; abel

include G in
/-- **Logarithms are closed under addition.** -/
theorem lg_add (hrm : (G.sys B).Fits ∨ n = 1) (g h : Γ) : ∃ k, lg B ρ k = lg B ρ g + lg B ρ h := by
  obtain ⟨k,hk⟩ := G.absorb B hrm (2*(m*n)) 1 le_rfl (by omega) (lg B ρ h)
    (AddSubgroup.subset_closure ⟨[h],by simp,rfl⟩) g
  exact ⟨k,hk.symm⟩
include G in
/-- **Logarithms are closed under commutators.** -/
theorem lg_br (hrm : (G.sys B).Fits ∨ n = 1) (g h : Γ) : ∃ k, lg B ρ k = br (lg B ρ g) (lg B ρ h) := by
  obtain ⟨k,hk⟩ := G.absorb B hrm (2*(m*n)) 1 le_rfl (by omega) (br (lg B ρ g) (lg B ρ h))
    (AddSubgroup.subset_closure ⟨[g,h],by simp,rfl⟩) 1
  exact ⟨k,by rw [← hk,lg_one,zero_add]⟩
include G in
theorem lg_neg (g : Γ) : lg B ρ g⁻¹ = - lg B ρ g := by
  rw [← B.log_Exp (B.small_neg (G.small_lg B g)),G.Exp_neg_lg B,lg]

end GroupFamily
end
end Flow
