import Flow21123.Dynkin
import Mathlib.Data.List.Lex
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Data.Set.Finite.List

/-!
# Integrality of Lie elements

A word is Lyndon if it is strictly smaller than each of its proper nonempty suffixes. Bracketings
of Lyndon words along their minimal suffixes (`Std` trees) span the free Lie ring over `ℤ`, and
each has its own word as smallest word, with coefficient one. Consequently a rational Lie element
whose *associative* coefficients have admissible denominators is a combination of brackets with
the *same* denominators (`purity`). This is the free Lie ring being a pure subgroup of the free
associative ring, in the quantitative form needed for division in torsion modules.
-/

namespace Flow
noncomputable section
open Finset
open scoped Classical

/-! ## Lexicographic comparison of lists -/

section lists
variable {ι : Type*} [LinearOrder ι]

lemma lex_left (u : List ι) {v w : List ι} (h : v < w) : u ++ v < u ++ w := by
  induction u with
  | nil => exact h
  | cons a u ih => exact List.cons_lt_cons_iff.mpr (Or.inr ⟨rfl,ih⟩)
lemma lex_left_le (u : List ι) {v w : List ι} (h : v ≤ w) : u ++ v ≤ u ++ w := by
  rcases h.lt_or_eq with h|rfl
  · exact (lex_left u h).le
  · exact le_rfl
lemma lex_ext {u v : List ι} (h : u < v) (hp : ¬ u <+: v) (x y : List ι) : u ++ x < v ++ y := by
  induction u generalizing v with
  | nil => exact absurd List.nil_prefix hp
  | cons a u ih =>
    cases v with
    | nil => exact absurd h (List.not_lt_nil _)
    | cons b v =>
      rcases List.cons_lt_cons_iff.mp h with h'|⟨rfl,h'⟩
      · exact List.cons_lt_cons_iff.mpr (Or.inl h')
      · exact List.cons_lt_cons_iff.mpr (Or.inr ⟨rfl,ih h' fun hh => hp (by
          simpa [List.cons_prefix_cons] using hh)⟩)
lemma lex_prefix (u : List ι) {v : List ι} (h : v ≠ []) : u < u ++ v := by
  induction u with
  | nil =>
    cases v with
    | nil => exact absurd rfl h
    | cons a v => exact List.nil_lt_cons a v
  | cons a u ih => exact List.cons_lt_cons_iff.mpr (Or.inr ⟨rfl,ih⟩)
lemma lex_same {u v : List ι} (h : u < v) (hl : v.length ≤ u.length) (x y : List ι) :
    u ++ x < v ++ y :=
  lex_ext h (fun hp => h.ne (hp.eq_of_length_le hl)) x y

def Lyn (w : List ι) : Prop := w ≠ [] ∧ ∀ u v, w = u ++ v → u ≠ [] → v ≠ [] → w < v

lemma lyn_lt {u v : List ι} (hu : u ≠ []) (hv : Lyn v) (h : u < v) : u ++ v < v := by
  by_cases hp : u <+: v
  · obtain ⟨w,rfl⟩ := hp
    have hw : w ≠ [] := by rintro rfl; simp at h
    exact lex_left u (hv.2 u w rfl hu hw)
  · simpa using lex_ext h hp v []

lemma lyn_append {u v : List ι} (hu : Lyn u) (hv : Lyn v) (h : u < v) : Lyn (u++v) := by
  refine ⟨by simp [hu.1],fun a b hab ha hb => ?_⟩
  have hl := lyn_lt hu.1 hv h
  rcases List.append_eq_append_iff.mp hab with ⟨c,rfl,rfl⟩|⟨c,rfl,rfl⟩
  · by_cases hc : c = []
    · subst hc; simpa using hl
    · exact hl.trans (hv.2 c b rfl hc hb)
  · by_cases hc : c = []
    · subst hc; simpa using hl
    · exact lex_ext (hu.2 a c rfl ha hc) (fun hp => by
        have h1 := hp.length_le
        have h2 := List.length_pos_of_ne_nil ha
        rw [List.length_append] at h1
        omega) v v

lemma lyn_swap {u v : List ι} (hu : u ≠ []) (hv : Lyn v) (h : u < v) : u ++ v < v ++ u := by
  have := lex_same (lyn_lt hu hv h) (by simp) [] u
  simpa using this
end lists

/-! ## Standard bracketings -/

inductive Tree (ι : Type*) where
  | leaf : ι → Tree ι
  | node : Tree ι → Tree ι → Tree ι

namespace Tree
variable {ι : Type*}
def word : Tree ι → List ι
  | leaf a => [a]
  | node s t => s.word ++ t.word
def poly : Tree ι → Poly ι
  | leaf a => X a
  | node s t => br s.poly t.poly
lemma word_ne (t : Tree ι) : t.word ≠ [] := by
  induction t with
  | leaf a => simp [word]
  | node s t hs ht => simp [word,hs]
lemma word_pos (t : Tree ι) : 0 < t.word.length := List.length_pos_of_ne_nil t.word_ne

variable [LinearOrder ι]
/-- The second factor is not larger than the last factor of the first one. -/
def Fits : Tree ι → List ι → Prop
  | leaf _, _ => True
  | node _ r, w => w ≤ r.word
def Std : Tree ι → Prop
  | leaf _ => True
  | node s t => Std s ∧ Std t ∧ s.word < t.word ∧ s.Fits t.word

lemma Std.lyn {t : Tree ι} (h : t.Std) : Lyn t.word := by
  induction t with
  | leaf a =>
    refine ⟨by simp [word],fun u v huv hu hv => ?_⟩
    have := congrArg List.length huv
    have := List.length_pos_of_ne_nil hu
    have := List.length_pos_of_ne_nil hv
    simp [word] at *; omega
  | node s t hs ht => exact lyn_append (hs h.1) (ht h.2.1) h.2.2.1

lemma Std.min_suffix {s t : Tree ι} (h : (node s t).Std) :
    ∀ a b, (node s t).word = a ++ b → a ≠ [] → b ≠ [] → t.word ≤ b := by
  induction s generalizing t with
  | leaf x =>
    intro a b hab ha hb
    rcases List.append_eq_append_iff.mp hab with ⟨c,rfl,hc⟩|⟨c,hc,rfl⟩
    · by_cases h0 : c = []
      · subst h0; simp [hc]
      · exact (h.2.1.lyn.2 c b hc h0 hb).le
    · by_cases h0 : c = []
      · subst h0; simp
      · have := congrArg List.length hc
        have := List.length_pos_of_ne_nil ha
        have := List.length_pos_of_ne_nil h0
        simp [word] at *; omega
  | node s₁ s₂ ih _ =>
    intro a b hab ha hb
    rcases List.append_eq_append_iff.mp hab with ⟨c,rfl,hc⟩|⟨c,hc,rfl⟩
    · by_cases h0 : c = []
      · subst h0; simp [hc]
      · exact (h.2.1.lyn.2 c b hc h0 hb).le
    · by_cases h0 : c = []
      · subst h0; simp
      · exact (h.2.2.2.trans (ih h.1 a c hc ha h0)).trans (lex_prefix c t.word_ne).le

lemma Std.unique {s t : Tree ι} (hs : s.Std) (ht : t.Std) (h : s.word = t.word) : s = t := by
  induction s generalizing t with
  | leaf a =>
    cases t with
    | leaf b => simp [word] at h; rw [h]
    | node b c =>
      have := congrArg List.length h
      have := b.word_pos
      have := c.word_pos
      simp [word] at *; omega
  | node s₁ s₂ h₁ h₂ =>
    cases t with
    | leaf b =>
      have := congrArg List.length h
      have := s₁.word_pos
      have := s₂.word_pos
      simp [word] at *; omega
    | node t₁ t₂ =>
      have e : s₂.word = t₂.word := le_antisymm
        (hs.min_suffix _ _ h t₁.word_ne t₂.word_ne) (ht.min_suffix _ _ h.symm s₁.word_ne s₂.word_ne)
      have e' : s₁.word = t₁.word := by
        change s₁.word ++ s₂.word = t₁.word ++ t₂.word at h
        rw [e] at h; exact List.append_cancel_right h
      rw [h₁ hs.1 ht.1 e',h₂ hs.2.1 ht.2.1 e]

end Tree

/-! ## The leading word -/

section leading
variable {ι : Type*}
def Supp (P : FreeMonoid ι → Prop) (f : Poly ι) : Prop := ∀ w, f w ≠ 0 → P w
variable {P Q R : FreeMonoid ι → Prop} {f g : Poly ι}
lemma Supp.zero : Supp P 0 := fun _ h => absurd rfl h
lemma Supp.mono (hf : Supp P f) (h : ∀ w, P w → Q w) : Supp Q f := fun w hw => h _ (hf w hw)
lemma Supp.add (hf : Supp P f) (hg : Supp P g) : Supp P (f+g) := fun w hw => by
  by_cases h : f w = 0
  · exact hg w (by rwa [add_app,h,zero_add] at hw)
  · exact hf w h
lemma Supp.neg (hf : Supp P f) : Supp P (-f) := fun w hw => hf w (by rwa [neg_app,neg_ne_zero] at hw)
lemma Supp.sub (hf : Supp P f) (hg : Supp P g) : Supp P (f-g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg
lemma Supp.term {w : FreeMonoid ι} (h : P w) (q : ℚ) : Supp P (mon w q) := fun v hv => by
  rw [mon_apply] at hv
  split at hv
  · subst w; exact h
  · exact absurd rfl hv
lemma Supp.mul (hf : Supp P f) (hg : Supp Q g) (h : ∀ u v, P u → Q v → R (u*v)) :
    Supp R (f*g) := by
  refine indSupport (R:=fun a => Supp R (a*g)) f (by dsimp only; rw [zero_mul]; exact Supp.zero)
    (fun x y hx hy => by dsimp only; rw [add_mul]; exact hx.add hy) fun w hw => ?_
  refine indSupport (R:=fun a => Supp R (mon w (f w)*a)) g
    (by dsimp only; rw [mul_zero]; exact Supp.zero)
    (fun x y hx hy => by dsimp only; rw [mul_add]; exact hx.add hy) fun v hv => ?_
  dsimp only
  rw [mon_mul]
  exact Supp.term (h _ _ (hf w hw) (hg v hv)) _

variable [LinearOrder ι]
def Above (u : List ι) (w : FreeMonoid ι) : Prop := len w = u.length ∧ u < w.toList

/-- The word of a standard tree is its smallest word and has coefficient one. -/
lemma Tree.Std.leading {t : Tree ι} (h : t.Std) :
    ∃ f, t.poly = mon (FreeMonoid.ofList t.word) 1 + f ∧ Supp (Above t.word) f := by
  induction t with
  | leaf a => exact ⟨0,by rw [add_zero]; rfl,Supp.zero⟩
  | node s t hs ht =>
    obtain ⟨f,ef,hf⟩ := hs h.1
    obtain ⟨g,eg,hg⟩ := ht h.2.1
    let S := mon (FreeMonoid.ofList s.word) (1:ℚ)
    let T := mon (FreeMonoid.ofList t.word) (1:ℚ)
    have hST : S*T = mon (FreeMonoid.ofList (s.word++t.word)) 1 := by
      simp only [S,T,mon_mul,one_mul]; rfl
    refine ⟨S*g+f*T+f*g-(t.poly*s.poly),?_,?_⟩
    · change br s.poly t.poly = mon (FreeMonoid.ofList (s.word++t.word)) 1 + _
      rw [← hST,br]
      nth_rw 1 [ef,eg]
      change (S+f)*(T+g) - _ = _
      noncomm_ring
    have hge {u : List ι} {F f' : Poly ι} (e : F = mon (FreeMonoid.ofList u) 1 + f')
        (hf' : Supp (Above u) f') : Supp (fun w => len w = u.length ∧ u ≤ w.toList) F := by
      rw [e]
      exact (Supp.term (by exact ⟨rfl,le_rfl⟩) 1).add (hf'.mono fun w hw => ⟨hw.1,hw.2.le⟩)
    have hS : Supp (fun w => w = FreeMonoid.ofList s.word) S :=
      Supp.term (P:=fun w => w = FreeMonoid.ofList s.word) rfl _
    have hT : Supp (fun w => w = FreeMonoid.ofList t.word) T :=
      Supp.term (P:=fun w => w = FreeMonoid.ofList t.word) rfl _
    refine Supp.sub (Supp.add (Supp.add ?_ ?_) ?_) ?_
    · refine hS.mul hg fun u v hu hv => ?_
      subst hu
      exact ⟨by rw [len_mul,hv.1]; simp [Tree.word],lex_left _ hv.2⟩
    · refine hf.mul hT fun u v hu hv => ?_
      subst hv
      exact ⟨by rw [len_mul,hu.1]; simp [Tree.word],lex_same hu.2 hu.1.le _ _⟩
    · refine hf.mul hg fun u v hu hv => ?_
      exact ⟨by rw [len_mul,hu.1,hv.1]; simp [Tree.word],lex_same hu.2 hu.1.le _ _⟩
    · refine (hge eg hg).mul (hge ef hf) fun u v hu hv => ?_
      refine ⟨by rw [len_mul,hu.1,hv.1]; simp [Tree.word,add_comm],?_⟩
      have h0 := lyn_swap s.word_ne h.2.1.lyn h.2.2.1
      refine h0.trans_le ?_
      change _ ≤ u.toList ++ v.toList
      rcases hu.2.lt_or_eq with h'|h'
      · exact (lex_same h' hu.1.le _ _).le
      · rw [← h']; exact lex_left_le _ hv.2
end leading

/-! ## Standard brackets span -/

section span
variable {ι : Type*} [LinearOrder ι]

def StdSpan (n : ℕ) (W : List ι) : AddSubgroup (Poly ι) :=
  AddSubgroup.closure {f | ∃ t : Tree ι, t.Std ∧ t.word.length = n ∧ W ≤ t.word ∧ f = t.poly}
lemma StdSpan.mono {n : ℕ} {W W' : List ι} (h : W' ≤ W) : StdSpan n W ≤ StdSpan n W' :=
  AddSubgroup.closure_mono fun _ ⟨t,h1,h2,h3,h4⟩ => ⟨t,h1,h2,h.trans h3,h4⟩

lemma StdSpan.br_mem {n k : ℕ} {W W' : List ι} {x y : Poly ι} (hy : y ∈ StdSpan k W)
    (h : ∀ t : Tree ι, t.Std → t.word.length = k → W ≤ t.word → br x t.poly ∈ StdSpan n W') :
    br x y ∈ StdSpan n W' := by
  exact closure_map (brL x) (by rintro _ ⟨t,h1,h2,h3,rfl⟩; exact h t h1 h2 h3) hy

variable [Finite ι]

lemma std_bracket (n : ℕ) : ∀ s t : Tree ι, s.Std → t.Std → s.word < t.word →
    s.word.length + t.word.length = n → br s.poly t.poly ∈ StdSpan n (s.word ++ t.word) := by
  induction n using Nat.strong_induction_on with
  | _ n outer =>
  let V := {l : List ι // l.length = n}
  haveI : Finite V := (List.finite_length_eq ι n).to_subtype
  have wf : WellFounded (fun a b : V => b < a) := (inferInstance : WellFoundedGT V).wf
  suffices H : ∀ W : V, ∀ k : ℕ, ∀ s t : Tree ι, s.word.length ≤ k → s.Std → t.Std →
      s.word < t.word → s.word ++ t.word = W.1 → br s.poly t.poly ∈ StdSpan n (s.word ++ t.word) from
    fun s t hs ht h hl => H ⟨s.word ++ t.word,by simpa using hl⟩ _ s t le_rfl hs ht h rfl
  intro W
  induction W using wf.induction with
  | _ W inner =>
  intro k
  induction k with
  | zero => intro s t h; have := s.word_pos; omega
  | succ k ih =>
    intro s t hk hs ht hst hW
    have hlen : s.word.length + t.word.length = n := by rw [← W.2,← hW]; simp
    have direct (hf : s.Fits t.word) : br s.poly t.poly ∈ StdSpan n (s.word ++ t.word) :=
      AddSubgroup.subset_closure ⟨.node s t,⟨hs,ht,hst,hf⟩,by simpa [Tree.word] using hlen,le_rfl,rfl⟩
    cases s with
    | leaf x => exact direct trivial
    | node a b =>
      by_cases hb : t.word ≤ b.word
      · exact direct hb
      push_neg at hb
      have hab := hs.2.2.1
      have ha := a.word_pos
      have hb0 := b.word_pos
      simp only [Tree.word,List.length_append] at hlen hk hW hst ⊢
      -- a strictly larger word is available by the well-founded hypothesis
      have larger (u v : Tree ι) (hu : u.Std) (hv : v.Std) (huv : u.word < v.word)
          (hl : u.word.length + v.word.length = n) (hgt : a.word ++ b.word ++ t.word < u.word ++ v.word) :
          br u.poly v.poly ∈ StdSpan n (a.word ++ b.word ++ t.word) :=
        StdSpan.mono hgt.le (inner ⟨u.word++v.word,by simpa using hl⟩
          (by change W.1 < u.word ++ v.word; rwa [← hW]) _ u v le_rfl hu hv huv rfl)
      change br (br a.poly b.poly) t.poly ∈ _
      rw [br_br]
      refine sub_mem ?_ ?_
      · refine StdSpan.br_mem (outer (b.word.length+t.word.length) (by omega) b t hs.2.1 ht hb rfl)
          fun r hr hl hW' => ?_
        have har : a.word < r.word := (hab.trans (lex_prefix _ t.word_ne)).trans_le hW'
        have hge : a.word ++ b.word ++ t.word ≤ a.word ++ r.word := by
          rw [List.append_assoc]; exact lex_left_le _ hW'
        rcases hge.lt_or_eq with h|h
        · exact larger a r hs.1 hr har (by omega) h
        · rw [h]; exact ih a r (by omega) hs.1 hr har (by rw [← h]; exact hW)
      · refine StdSpan.br_mem (outer (a.word.length+t.word.length) (by omega) a t hs.1 ht
          (hab.trans hb) rfl) fun r hr hl hW' => ?_
        rcases lt_trichotomy b.word r.word with h|h|h
        · exact larger b r hs.2.1 hr h (by omega)
            (lex_same (hs.lyn.2 a.word b.word rfl a.word_ne b.word_ne) (by simp [Tree.word]) _ _)
        · rw [hs.2.1.unique hr h,br_self]; exact zero_mem _
        · rw [br_symm]
          refine neg_mem (larger r b hr hs.2.1 h (by omega) ?_)
          have h1 : a.word ++ b.word ++ t.word < a.word ++ t.word ++ b.word := by
            rw [List.append_assoc,List.append_assoc]
            exact lex_left _ (lyn_swap b.word_ne ht.lyn hb)
          refine h1.trans_le ?_
          rcases hW'.lt_or_eq with h'|h'
          · exact (lex_same h' (by rw [hl]; simp) _ _).le
          · rw [h']

lemma std_any (s t : Tree ι) (hs : s.Std) (ht : t.Std) :
    br s.poly t.poly ∈ StdSpan (s.word.length + t.word.length) [] := by
  have hn (W : List ι) : [] ≤ W := by cases W with
    | nil => exact le_rfl
    | cons a W => exact (List.nil_lt_cons a W).le
  rcases lt_trichotomy s.word t.word with h|h|h
  · exact StdSpan.mono (hn _) (std_bracket _ s t hs ht h rfl)
  · rw [hs.unique ht h,br_self]; exact zero_mem _
  · rw [br_symm,add_comm]
    exact neg_mem (StdSpan.mono (hn _) (std_bracket _ t s ht hs h rfl))

lemma nest_std (l : List ι) (h : l ≠ []) : nest X l ∈ StdSpan l.length ([] : List ι) := by
  induction l with
  | nil => exact absurd rfl h
  | cons a l ih =>
    by_cases h' : l = []
    · subst h'
      exact AddSubgroup.subset_closure ⟨.leaf a,trivial,rfl,(List.nil_lt_cons a []).le,rfl⟩
    · rw [nest_cons _ _ h']
      refine StdSpan.br_mem (ih h') fun t ht hl _ => ?_
      have := std_any (.leaf a) t trivial ht
      rwa [hl,show (Tree.leaf a).word.length = 1 from rfl,add_comm] at this
end span

/-! ## Lie polynomials with admissible denominators -/

section lie
variable {ι : Type*} {p i j l l' : ℕ} {f g : Poly ι}

/-- Sums of `q [w]` with `p^s q` integral at `p`, `(p-1)s + i ≤ |w|` and `l ≤ |w|`. -/
def LieAdm (p i l : ℕ) : AddSubgroup (Poly ι) :=
  AddSubgroup.closure {f | ∃ (w : FreeMonoid ι) (q : ℚ) (s : ℕ), (p-1)*s+i ≤ len w ∧ l ≤ len w ∧
    (p:ℚ)^s*q ∈ Zp p ∧ f = q • comb w}

lemma LieAdm.gen {w : FreeMonoid ι} {q : ℚ} {s : ℕ} (h : (p-1)*s+i ≤ len w) (h' : l ≤ len w)
    (hq : (p:ℚ)^s*q ∈ Zp p) : q • comb w ∈ LieAdm p i l :=
  AddSubgroup.subset_closure ⟨w,q,s,h,h',hq,rfl⟩
lemma LieAdm.mono (hi : j ≤ i) (hl : l' ≤ l) : (LieAdm p i l : AddSubgroup (Poly ι)) ≤ LieAdm p j l' :=
  AddSubgroup.closure_mono fun _ ⟨w,q,s,h1,h2,h3⟩ => ⟨w,q,s,by omega,by omega,h3⟩
lemma LieAdm.letter (a : ι) : X a ∈ LieAdm p 1 1 := by
  have := LieAdm.gen (p:=p) (i:=1) (l:=1) (w:=FreeMonoid.of a) (q:=1) (s:=0) (by simp) (by simp)
    (by simp [one_mem])
  rwa [one_smul] at this
lemma LieAdm.word {w : FreeMonoid ι} (h : i ≤ len w) (h' : l ≤ len w) : comb w ∈ LieAdm p i l := by
  have := LieAdm.gen (p:=p) (i:=i) (l:=l) (w:=w) (q:=1) (s:=0) (by simpa using h) h' (by simp [one_mem])
  rwa [one_smul] at this

/-- Division of a Lie polynomial. -/
lemma LieAdm.scale (hf : f ∈ LieAdm p i l) {q : ℚ} {t : ℕ} (hq : (p:ℚ)^t*q ∈ Zp p)
    (h : (p-1)*t+j ≤ i) : q • f ∈ LieAdm p j l := by
  refine closure_map (smulQ q) ?_ hf
  rintro _ ⟨w,r,s,h1,h2,h3,rfl⟩
  rw [smulQ_apply,← mul_smul]
  exact LieAdm.gen (s:=s+t) (by rw [Nat.mul_add]; omega) h2
    (by rw [pow_add,show (p:ℚ)^s*p^t*(q*r) = (p^t*q)*(p^s*r) by ring]; exact mul_mem hq h3)

lemma nest_br (u v : List ι) (hu : u ≠ []) (hv : v ≠ []) :
    br (nest X u) (nest X v) ∈ AddSubgroup.closure
      {f : Poly ι | ∃ w : List ι, w.length = u.length+v.length ∧ f = nest X w} := by
  induction u generalizing v with
  | nil => exact absurd rfl hu
  | cons a u ih =>
    by_cases h : u = []
    · subst h
      exact AddSubgroup.subset_closure ⟨a :: v,by simp [add_comm],(nest_cons _ _ hv).symm⟩
    rw [nest_cons _ _ h,br_br]
    refine sub_mem ?_ ?_
    · have hpos := List.length_pos_of_ne_nil h
      refine closure_map (brL (X a)) ?_ (ih v h hv)
      rintro _ ⟨w,hw,rfl⟩
      exact AddSubgroup.subset_closure ⟨a :: w,by simp [hw]; omega,(nest_cons _ _ (by
        rintro rfl; simp at hw; omega)).symm⟩
    · rw [← nest_cons _ _ hv]
      have := ih (a::v) h (by simp)
      rwa [show (a::u).length + v.length = u.length + (a::v).length by simp; omega]

/-- Lie polynomials with admissible denominators form a graded Lie ring. -/
lemma LieAdm.bracket (hf : f ∈ LieAdm p i l) (hg : g ∈ LieAdm p j l') (hi : 1 ≤ i) (hj : 1 ≤ j) :
    br f g ∈ LieAdm p (i+j) (l+l') := by
  refine closure_map (brR g) ?_ hf
  rintro _ ⟨u,q,s,h1,h2,h3,rfl⟩
  refine closure_map (brL (q • comb u)) ?_ hg
  rintro _ ⟨v,r,t,h4,h5,h6,rfl⟩
  rw [brL_apply,smul_br,br_smul,← mul_smul]
  have hu : u.toList ≠ [] := by intro h; simp [len,h] at h1; omega
  have hv : v.toList ≠ [] := by intro h; simp [len,h] at h4; omega
  refine closure_map (smulQ (q*r)) ?_ (nest_br u.toList v.toList hu hv)
  rintro _ ⟨w,hw,rfl⟩
  change w.length = len u+len v at hw
  exact LieAdm.gen (w:=FreeMonoid.ofList w) (s:=s+t) (by rw [len_ofList,hw,Nat.mul_add]; omega)
    (by rw [len_ofList,hw]; omega)
    (by rw [pow_add,show (p:ℚ)^s*p^t*(q*r) = (p^s*q)*(p^t*r) by ring]; exact mul_mem h3 h6)

lemma nest_supp (l : List ι) : Supp (fun w => len w = l.length) (nest X l : Poly ι) := by
  induction l with
  | nil => exact Supp.zero
  | cons a l ih =>
    by_cases h : l = []
    · subst h; exact Supp.term (by simp) _
    · rw [nest_cons _ _ h]
      have hX : Supp (fun w : FreeMonoid ι => len w = 1) (X a) := Supp.term (by simp) _
      exact (hX.mul ih fun u v hu hv => by rw [len_mul,hu,hv]; simp [add_comm]).sub
        (ih.mul hX fun u v hu hv => by rw [len_mul,hu,hv]; simp)

lemma nest_adm (l : List ι) : Adm p l.length (nest X l : Poly ι) := by
  induction l with
  | nil => exact Adm.zero
  | cons a l ih =>
    by_cases h : l = []
    · subst h; exact Adm.X a
    · rw [nest_cons _ _ h,List.length_cons]
      exact (((Adm.X a).mul ih).mono (by omega)).sub ((ih.mul (Adm.X a)))

lemma LieAdm.adm (hf : f ∈ LieAdm p i l) : Adm p i f := by
  induction hf using AddSubgroup.closure_induction with
  | mem f hf =>
    obtain ⟨w,q,s,h1,h2,h3,rfl⟩ := hf
    exact (nest_adm w.toList).scale h3 h1
  | zero => exact Adm.zero
  | add _ _ _ _ a b => exact a.add b
  | neg _ _ a => exact a.neg
lemma LieAdm.hi (hf : f ∈ LieAdm p i l) : Hi l f := by
  induction hf using AddSubgroup.closure_induction with
  | mem f hf =>
    obtain ⟨w,q,s,h1,h2,h3,rfl⟩ := hf
    exact ((nest_hi w.toList).mono h2).scale q
  | zero => exact Hi.zero _
  | add _ _ _ _ a b => exact a.add b
  | neg _ _ a => exact a.neg

lemma tree_lie {n : ℕ} (t : Tree ι) (hn : t.word.length = n) :
    t.poly ∈ AddSubgroup.closure {f : Poly ι | ∃ w : List ι, w.length = n ∧ f = nest X w} := by
  induction t generalizing n with
  | leaf a => exact AddSubgroup.subset_closure ⟨[a],hn,rfl⟩
  | node s t hs ht =>
    have p1 := s.word_pos
    have p2 := t.word_pos
    rw [Tree.word,List.length_append] at hn
    refine closure_map (brR t.poly) ?_ (hs rfl)
    rintro _ ⟨u,hu,rfl⟩
    refine closure_map (brL (nest X u)) ?_ (ht rfl)
    rintro _ ⟨v,hv,rfl⟩
    have := nest_br u v (by rintro rfl; simp at hu; omega) (by rintro rfl; simp at hv; omega)
    rwa [hu,hv,hn] at this

variable [LinearOrder ι] [Finite ι]

omit [Finite ι] in
lemma purity_aux (c : Tree ι →₀ ℚ) : (∀ t ∈ c.support, t.Std) →
    Adm p i (c.sum fun t q => q • t.poly) → Hi l (c.sum fun t q => q • t.poly) →
    (c.sum fun t q => q • t.poly) ∈ LieAdm p i l := by
  induction hN : c.support.card using Nat.strong_induction_on generalizing c with
  | _ N ih =>
  intro hstd hA hH
  by_cases h0 : c.support = ∅
  · rw [Finsupp.support_eq_empty.mp h0,Finsupp.sum_zero_index]; exact zero_mem _
  obtain ⟨t,ht,hmin⟩ := exists_min_image c.support Tree.word (nonempty_iff_ne_empty.mpr h0)
  have hts := hstd t ht
  have hval : (c.sum fun t q => q • t.poly) (FreeMonoid.ofList t.word) = c t := by
    rw [← atWord_apply,Finsupp.sum,map_sum,sum_eq_single_of_mem t ht]
    · rw [map_smul,atWord_apply]
      obtain ⟨f,e,hf⟩ := hts.leading
      have : f (FreeMonoid.ofList t.word) = 0 := by
        by_contra h; exact lt_irrefl _ (hf _ h).2
      rw [e,add_app,this,mon_apply,if_pos rfl,add_zero,smul_eq_mul,mul_one]
    · intro s hs hne
      rw [map_smul,atWord_apply]
      have hlt : t.word < s.word := lt_of_le_of_ne (hmin s hs) fun h =>
        hne ((hstd s hs).unique hts h.symm)
      obtain ⟨f,e,hf⟩ := (hstd s hs).leading
      have : f (FreeMonoid.ofList t.word) = 0 := by
        by_contra h; exact lt_asymm hlt (hf _ h).2
      rw [e,add_app,this,mon_apply,if_neg (fun h => hlt.ne' (FreeMonoid.ofList.injective h)),add_zero,smul_zero]
  have hct : c t ≠ 0 := Finsupp.mem_support_iff.mp ht
  have hlen : l ≤ t.word.length := by
    by_contra h
    exact hct (hval ▸ hH _ (by rw [len_ofList]; omega))
  obtain ⟨s,h1,h2⟩ := (hA (FreeMonoid.ofList t.word)).resolve_left (by rw [hval]; exact hct)
  rw [hval] at h2
  rw [len_ofList] at h1
  have hlead : c t • t.poly ∈ LieAdm p i l := by
    refine closure_map (smulQ (c t)) ?_ (tree_lie t rfl)
    rintro _ ⟨w,hw,rfl⟩
    exact LieAdm.gen (w:=FreeMonoid.ofList w) (s:=s) (by rw [len_ofList,hw]; exact h1)
      (by rw [len_ofList,hw]; exact hlen) h2
  have hsplit : (c.sum fun t q => q • t.poly) =
      c t • t.poly + (c.erase t).sum fun t q => q • t.poly := (Finsupp.add_sum_erase c t _ ht).symm
  have hrest : (c.erase t).sum (fun t q => q • t.poly) =
      (c.sum fun t q => q • t.poly) - c t • t.poly := by rw [hsplit]; abel
  rw [hsplit]
  refine add_mem hlead (ih _ ?_ (c.erase t) rfl ?_ ?_ ?_)
  · rw [← hN,Finsupp.support_erase]; exact card_erase_lt_of_mem ht
  · intro s hs
    rw [Finsupp.support_erase] at hs
    exact hstd s (mem_of_mem_erase hs)
  · rw [hrest]; exact hA.sub (LieAdm.adm hlead)
  · rw [hrest]; exact hH.sub (LieAdm.hi hlead)

/-- **Purity.** If `D f = deg · f` and the coefficients of `f` have admissible denominators, then
`f` is a sum of brackets with the same denominators. -/
theorem purity (hD : D f = Euler f) (hi : 1 ≤ i) (hf : Adm p i f) (hl : Hi l f) :
    f ∈ LieAdm p i l := by
  have h1 : Hi 1 f := hf.high.mono hi
  -- divide `D f = deg · f` by the degree
  let I : Op ι := extend fun w => mon w ((len w:ℚ)⁻¹)
  have hE : I (Euler f) = f := by
    refine indSupport (R:=fun a => I (Euler a) = a) f (by simp)
      (fun x y hx hy => by dsimp only at *; rw [map_add,map_add,hx,hy]) fun w hw => ?_
    have h : (len w:ℚ) ≠ 0 := by
      have : 1 ≤ len w := le_of_not_gt fun h => hw (h1 w h)
      positivity
    dsimp only [I]
    rw [Euler_mon,extend_mon,smul_mon,mul_assoc,mul_inv_cancel₀ h,mul_one]
  have hI (w : FreeMonoid ι) : I (comb w) = (len w:ℚ)⁻¹ • comb w := by
    have := nest_supp w.toList
    change Supp _ (comb w) at this
    refine indSupport (R:=fun a => I a = (len w:ℚ)⁻¹ • a) (comb w) (by simp)
      (fun x y hx hy => by dsimp only at *; rw [map_add,hx,hy,smul_add]) fun v hv => ?_
    dsimp only [I]
    rw [extend_mon,smul_mon,smul_mon,show len v = len w from this v hv,mul_comm]
  have hspan : f ∈ Submodule.span ℚ (Tree.poly '' {t : Tree ι | t.Std}) := by
    rw [← hE,← hD]
    refine indSupport (R:=fun a => I (D a) ∈ _) f (by simp)
      (fun x y hx hy => by dsimp only at *; rw [map_add,map_add]; exact add_mem hx hy) fun w hw => ?_
    dsimp only
    rw [D_mon,map_smul,hI]
    refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ?_)
    have hne : w.toList ≠ [] := by
      intro h
      exact hw (h1 w (by simp [len,h]))
    refine (AddSubgroup.closure_le (Submodule.span ℚ _).toAddSubgroup).mpr ?_ (nest_std w.toList hne)
    rintro _ ⟨t,ht,_,_,rfl⟩
    exact Submodule.subset_span ⟨t,ht,rfl⟩
  obtain ⟨c,hc,rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination ℚ).mp hspan
  have e : (Finsupp.linearCombination ℚ Tree.poly) c = c.sum fun t q => q • t.poly := rfl
  rw [e] at hf hl ⊢
  exact purity_aux c (fun t ht => (Finsupp.mem_supported _ _).mp hc ht) hf hl
end lie

end
end Flow
