import Flow21123.Formal
import Mathlib.Tactic.LinearCombination
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Evaluation of word polynomials with denominators

`S.Eval i f U` means that `f` is a finite sum of monomials `q w` with `p^s q` integral at `p`
and `2ms + i ≤ |w|`, and that `U` is the corresponding sum of the endomorphisms
`S.divW w s`. The value is independent of the presentation, even if two polynomials agree only
in lengths `< 2mn` (`transfer`). It is multiplicative (`Eval.mul`), divisions may be inserted
between two factors (`Eval.cross`), and letters may be replaced by polynomials with the same
value (`Eval.subst`).
-/

namespace Flow
noncomputable section
open Finset
open scoped Classical

/-- `c` is a residue modulo `p^n` of the `p`-integral rational number `q`. -/
def Res (p n : ℕ) (q : ℚ) (c : ℤ) : Prop :=
  ∃ (u : ℕ) (t : ℤ), u.Coprime p ∧ (q-c)*u = p^n*t

namespace Res
variable {p n : ℕ} {q r : ℚ} {c d : ℤ}
lemma int (c : ℤ) : Res p n c c := ⟨1,0,by simp,by simp⟩
lemma add (h : Res p n q c) (h' : Res p n r d) : Res p n (q+r) (c+d) := by
  obtain ⟨u,t,hu,e⟩ := h
  obtain ⟨v,s,hv,f⟩ := h'
  exact ⟨u*v,t*v+s*u,hu.mul_left hv,by push_cast; linear_combination (v:ℚ)*e+(u:ℚ)*f⟩
lemma neg (h : Res p n q c) : Res p n (-q) (-c) := by
  obtain ⟨u,t,hu,e⟩ := h
  exact ⟨u,-t,hu,by push_cast; linear_combination -e⟩
lemma mul (h : Res p n q c) (h' : Res p n r d) : Res p n (q*r) (c*d) := by
  obtain ⟨u,t,hu,e⟩ := h
  obtain ⟨v,s,hv,f⟩ := h'
  refine ⟨u*v,p^n*t*s+t*(d*v)+s*(c*u),hu.mul_left hv,?_⟩
  push_cast
  linear_combination (r*v)*e + (c*u:ℚ)*f + (p:ℚ)^n*t*f
lemma exists_of (hq : q ∈ Zp p) (n : ℕ) : ∃ c, Res p n q c := by
  obtain ⟨u,z,hu,e⟩ := hq
  have hc : IsCoprime (u:ℤ) ((p^n : ℕ) : ℤ) := Nat.isCoprime_iff_coprime.mpr (hu.pow_right n)
  obtain ⟨a,b,hab⟩ := hc
  refine ⟨z*a,u,z*b,hu,?_⟩
  have h : (a:ℚ)*u+b*p^n = 1 := by exact_mod_cast hab
  push_cast
  linear_combination e - (z:ℚ)*h
lemma dvd (h : Res p n 0 c) : (p:ℤ)^n ∣ c := by
  obtain ⟨u,t,hu,e⟩ := h
  have hc : IsCoprime ((p^n : ℕ) : ℤ) (u:ℤ) :=
    (Nat.isCoprime_iff_coprime.mpr (hu.pow_right n)).symm
  have : (c:ℤ)*u = p^n*(-t) := by
    have : (c:ℚ)*u = p^n*(-t) := by linear_combination -e
    exact_mod_cast this
  have hd : ((p^n:ℕ):ℤ) ∣ c*u := ⟨-t,by push_cast; exact this⟩
  exact_mod_cast hc.dvd_of_dvd_mul_right hd
end Res

namespace System
variable {ι κ : Type*} {M : Type*} [AddCommGroup M] {p m n : ℕ} (S : System ι M p m n)

include S in
lemma exponentE (T : EndZ M) : p^n • T = 0 := by ext; exact S.exponent _
include S in
lemma res_zero {c : ℤ} (h : Res p n 0 c) (T : EndZ M) : c • T = 0 := by
  obtain ⟨t,rfl⟩ := h.dvd
  rw [mul_comm,mul_smul,show ((p:ℤ)^n) • T = p^n • T by
    rw [← Nat.cast_smul_eq_nsmul ℤ]; push_cast; rfl,S.exponentE,smul_zero]
include S in
lemma res_eq {q : ℚ} {c d : ℤ} (h : Res p n q c) (h' : Res p n q d) (T : EndZ M) :
    c • T = d • T := by
  rw [← sub_eq_zero,← sub_smul]
  have := h.add h'.neg
  rw [add_neg_cancel] at this
  exact S.res_zero (by simpa [sub_eq_add_neg] using this) T

def Atom (i : ℕ) (w : FreeMonoid ι) (q : ℚ) (Y : EndZ M) : Prop :=
  ∃ (s : ℕ) (c : ℤ), 2*(m*s)+i ≤ len w ∧ Res p n ((p:ℚ)^s*q) c ∧ Y = c • S.divW w s

inductive Eval (i : ℕ) : Poly ι → EndZ M → Prop where
  | zero : Eval i 0 0
  | add {f g U V} : Eval i f U → Eval i g V → Eval i (f+g) (U+V)
  | term {w q T} : S.Atom i w q T → Eval i (mon w q) T

variable {S} {i j k N : ℕ} {w v : FreeMonoid ι} {q r : ℚ} {U V : EndZ M} {f g : Poly ι}

lemma Eval.weaken (h : S.Eval i f U) (hi : j ≤ i) : S.Eval j f U := by
  induction h with
  | zero => exact .zero
  | add _ _ x y => exact x.add y
  | term ht =>
    obtain ⟨s,c,hl,h⟩ := ht
    exact .term ⟨s,c,by omega,h⟩

lemma Eval.high (h : S.Eval i f U) : Hi i f := by
  induction h with
  | zero => exact Hi.zero _
  | add _ _ x y => exact x.add y
  | term ht =>
    obtain ⟨s,c,hl,_⟩ := ht
    exact Hi.term (by omega) _

lemma Eval.neg (h : S.Eval i f U) : S.Eval i (-f) (-U) := by
  induction h with
  | zero => simp only [neg_zero]; exact .zero
  | add _ _ x y => rw [neg_add,neg_add]; exact x.add y
  | @term w q T ht =>
    obtain ⟨s,c,hl,h,rfl⟩ := ht
    rw [show -mon w q = mon w (-q) from (Finsupp.single_neg _ _).symm,← neg_smul]
    exact .term ⟨s,-c,hl,by rw [mul_neg]; exact h.neg,rfl⟩
lemma Eval.sub (h : S.Eval i f U) (h' : S.Eval i g V) : S.Eval i (f-g) (U-V) := by
  simpa only [sub_eq_add_neg] using h.add h'.neg
lemma Eval.sum {α : Type*} {s : Finset α} {F : α → Poly ι} {T : α → EndZ M}
    (h : ∀ i ∈ s, S.Eval k (F i) (T i)) : S.Eval k (∑ i ∈ s, F i) (∑ i ∈ s, T i) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty]; exact .zero
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (h _ (mem_insert_self _ _)).add (ih fun j hj => h _ (mem_insert_of_mem hj))

/-! ### Uniqueness of values -/

lemma Atom.up {s t : ℕ} {c : ℤ} (hl : 2*(m*t) ≤ len w) (h : s ≤ t)
    (he : Res p n ((p:ℚ)^s*q) c) :
    ∃ c', Res p n ((p:ℚ)^t*q) c' ∧ c • S.divW w s = c' • S.divW w t := by
  refine ⟨↑(p^(t-s))*c,?_,?_⟩
  · have := (Res.int (p:=p) (n:=n) ((p^(t-s):ℕ):ℤ)).mul he
    rwa [show (((p^(t-s):ℕ):ℤ):ℚ)*(p^s*q) = p^t*q by
      push_cast; rw [← mul_assoc,← pow_add,Nat.sub_add_cancel h]] at this
  · rw [← S.reduceD hl h,mul_comm,mul_smul,Nat.cast_smul_eq_nsmul]

lemma Atom.add (hx : S.Atom 0 w q U) (hy : S.Atom 0 w r V) : S.Atom 0 w (q+r) (U+V) := by
  obtain ⟨s,c,hl,he,rfl⟩ := hx
  obtain ⟨t,d,hl',hf,rfl⟩ := hy
  have hm : 2*(m*max s t) ≤ len w := by
    rcases max_choice s t with h|h <;> rw [h] <;> omega
  obtain ⟨c',h1,h2⟩ := Atom.up (S:=S) hm (le_max_left s t) he
  obtain ⟨d',h3,h4⟩ := Atom.up (S:=S) hm (le_max_right s t) hf
  exact ⟨max s t,c'+d',by omega,by rw [mul_add]; exact h1.add h3,by rw [h2,h4,add_smul]⟩

lemma emptyAtom (S : System ι M p m n) (w : FreeMonoid ι) : S.Atom 0 w 0 0 :=
  ⟨0,0,by simp,by simpa using Res.int (p:=p) (n:=n) 0,by simp⟩

lemma decompose (h : S.Eval 0 f U) :
    ∃ F : FreeMonoid ι →₀ EndZ M, (∀ w, S.Atom 0 w (f w) (F w)) ∧ F.sum (fun _ Y => Y) = U := by
  induction h with
  | zero => exact ⟨0,fun w => S.emptyAtom w,by simp⟩
  | add _ _ x y =>
    obtain ⟨F,hF,eF⟩ := x
    obtain ⟨G,hG,eG⟩ := y
    exact ⟨F+G,fun w => (hF w).add (hG w), by rw [Finsupp.sum_add_index' (by simp)
      (by simp),eF,eG]⟩
  | @term w q T ht =>
    refine ⟨Finsupp.single w T,fun v => ?_, Finsupp.sum_single_index (by simp)⟩
    rw [mon_apply, Finsupp.single_apply]
    split
    · subst v; exact ht
    · exact S.emptyAtom v

lemma vanish (h : S.Eval 0 f U) (hf : Hi (2*(m*n)) f) : U = 0 := by
  obtain ⟨F,hF,rfl⟩ := decompose h
  suffices F = 0 by simp [this]
  ext1 w
  obtain ⟨s,c,hl,he,hv⟩ := hF w
  rw [hv,Finsupp.zero_apply]
  rcases lt_or_ge (len w) (2*(m*n)) with hw|hw
  · rw [hf w hw,mul_zero] at he
    exact S.res_zero he _
  · have hz : S.divW w s = 0 := by
      ext x
      obtain ⟨y,hy⟩ := S.output (s:=s) (w:=w) (by omega) (r:=n) (by omega) x
      exact hy.symm.trans (S.exponent y)
    rw [hz,smul_zero]

theorem transfer (hx : S.Eval 0 f U) (hy : S.Eval 0 g V)
    (he : EqLow (2*(m*n)) f g) : U = V := sub_eq_zero.mp (vanish (hx.sub hy) he)

lemma Eval.unique (hx : S.Eval i f U) (hy : S.Eval j f V) : U = V :=
  transfer (hx.weaken (Nat.zero_le _)) (hy.weaken (Nat.zero_le _)) (EqLow.refl _)

/-! ### Existence and algebra -/

lemma exists_term (S : System ι M p m n) {s : ℕ} (h : 2*(m*s)+i ≤ len w) (hq : (p:ℚ)^s*q ∈ Zp p) :
    ∃ U, S.Eval i (mon w q) U := by
  obtain ⟨c,hc⟩ := Res.exists_of hq n
  exact ⟨_,.term ⟨s,c,h,hc,rfl⟩⟩

lemma exists_eval (S : System ι M p m n) (hm : 2*m ≤ p-1) (hf : Adm p i f) :
    ∃ U, S.Eval i f U := by
  refine indSupport (R:=fun a => ∃ U, S.Eval i a U) f ⟨0,.zero⟩
    (fun x y ⟨U,hU⟩ ⟨V,hV⟩ => ⟨_,hU.add hV⟩) fun w hw => ?_
  obtain ⟨s,h1,h2⟩ := (hf w).resolve_left hw
  have := Nat.mul_le_mul_right s hm
  exact S.exists_term (s:=s) (by rw [← mul_assoc]; omega) h2

lemma plain (S : System ι M p m n) (w : FreeMonoid ι) (h : i ≤ len w) :
    S.Eval i (mon w 1) (S.E w) :=
  .term ⟨0,1,by simpa using h,by simpa using Res.int (p:=p) (n:=n) 1,by simp⟩
lemma unit (S : System ι M p m n) : S.Eval 0 1 1 := by
  simpa using S.plain (i:=0) 1 (by simp)
lemma letter (S : System ι M p m n) (b : ι) : S.Eval 1 (X b) (S.E (FreeMonoid.of b)) :=
  S.plain _ (by simp)

lemma Atom.mul (h : S.Atom i w q U) (h' : S.Atom j v r V) : S.Atom (i+j) (w*v) (q*r) (U*V) := by
  obtain ⟨s,c,hl,he,rfl⟩ := h
  obtain ⟨t,d,hl',hf,rfl⟩ := h'
  refine ⟨s+t,c*d,by rw [len_mul,Nat.mul_add]; omega,?_,?_⟩
  · rw [pow_add,show (p:ℚ)^s*p^t*(q*r) = (p^s*q)*(p^t*r) by ring]; exact he.mul hf
  · rw [S.product (by omega) (by omega),smul_mul_assoc,mul_smul_comm,mul_smul]

lemma Eval.mul (h : S.Eval i f U) (h' : S.Eval j g V) : S.Eval (i+j) (f*g) (U*V) := by
  induction h with
  | zero => rw [zero_mul,zero_mul]; exact .zero
  | add _ _ x y => rw [add_mul,add_mul]; exact x.add y
  | term ht =>
    induction h' with
    | zero => rw [mul_zero,mul_zero]; exact .zero
    | add _ _ x y => rw [mul_add,mul_add]; exact x.add y
    | term ht' => rw [mon_mul]; exact .term (ht.mul ht')

lemma Eval.pow (h : S.Eval 1 f U) (k : ℕ) : S.Eval k (f^k) (U^k) := by
  induction k with
  | zero => rw [pow_zero,pow_zero]; exact S.unit
  | succ k ih => rw [pow_succ,pow_succ]; exact ih.mul h

/-- Division of a polynomial, at the price of `2mt` in the length bound. -/
lemma Eval.scale (h : S.Eval i f U) {t : ℕ} (hq : (p:ℚ)^t*q ∈ Zp p) (hj : 2*(m*t)+j ≤ i) :
    ∃ V, S.Eval j (q • f) V := by
  induction h with
  | zero => exact ⟨0,by rw [smul_zero]; exact .zero⟩
  | add _ _ x y =>
    obtain ⟨U,hU⟩ := x
    obtain ⟨V,hV⟩ := y
    exact ⟨_,by rw [smul_add]; exact hU.add hV⟩
  | @term w r T ht =>
    obtain ⟨s,c,hl,he,_⟩ := ht
    obtain ⟨d,hd⟩ := Res.exists_of hq n
    rw [smul_mon]
    refine ⟨_,.term ⟨s+t,c*d,by rw [Nat.mul_add]; omega,?_,rfl⟩⟩
    rw [pow_add,show (p:ℚ)^s*p^t*(q*r) = (p^s*r)*(p^t*q) by ring]; exact he.mul hd

lemma Eval.nsmul (h : S.Eval i f U) (k : ℕ) : S.Eval i ((k:ℚ) • f) (k • U) := by
  induction k with
  | zero => rw [Nat.cast_zero,zero_smul,zero_smul]; exact .zero
  | succ k ih => rw [Nat.cast_succ,add_smul,one_smul,succ_nsmul]; exact ih.add h

lemma Eval.smul_res (h : S.Eval i f U) {d : ℤ} (hd : Res p n q d) : S.Eval i (q • f) (d • U) := by
  induction h with
  | zero => rw [smul_zero,smul_zero]; exact .zero
  | add _ _ x y => rw [smul_add,smul_add]; exact x.add y
  | @term w r T ht =>
    obtain ⟨s,c,hl,he,rfl⟩ := ht
    rw [smul_mon,← mul_smul]
    exact .term ⟨s,d*c,hl,by
      rw [show (p:ℚ)^s*(q*r) = q*(p^s*r) by ring]; exact hd.mul he,rfl⟩

/-- Values of `p`-integral multiples stay in any additive subgroup. -/
lemma Eval.smul_mem {H : AddSubgroup (EndZ M)} (h : S.Eval i f U) (hU : U ∈ H) (hq : q ∈ Zp p) :
    ∃ V ∈ H, S.Eval i (q • f) V := by
  obtain ⟨d,hd⟩ := Res.exists_of hq n
  exact ⟨d • U,H.zsmul_mem hU d,h.smul_res hd⟩

/-! ### Divisibility of the values -/

lemma Eval.deep {s : ℕ} (h : S.Eval (m*s) f U) (x : M) : ∃ y, p^s • y = U x := by
  induction h with
  | zero => exact ⟨0,by simp⟩
  | add _ _ a b =>
    obtain ⟨y,hy⟩ := a
    obtain ⟨z,hz⟩ := b
    exact ⟨y+z,by rw [smul_add,hy,hz]; rfl⟩
  | @term w r T ht =>
    obtain ⟨t,c,hl,he,rfl⟩ := ht
    obtain ⟨y,hy⟩ := S.output (w:=w) (s:=t) (r:=s) (by omega) (by omega) x
    exact ⟨c • y,by rw [smul_comm,hy]; rfl⟩

lemma Eval.kills {s : ℕ} (h : S.Eval (m*s) f U) (x : M) (hx : p^s • x = 0) : U x = 0 := by
  induction h with
  | zero => rfl
  | add _ _ a b => rw [LinearMap.add_apply,a,b,add_zero]
  | @term w r T ht =>
    obtain ⟨t,c,hl,he,rfl⟩ := ht
    obtain ⟨a,b,rfl,ha⟩ := cut w (2*(m*t)) (by omega)
    rw [len_mul] at hl
    have : S.divW (a*b) t = S.divW a t * S.E b := by
      simpa using S.product (u:=a) (v:=b) (s:=t) (t:=0) ha.ge (by simp)
    rw [this,LinearMap.smul_apply,Module.End.mul_apply,S.kills b s (by omega) x hx,map_zero,smul_zero]

/-- A vector killed by all words of length `i` is killed by all values of weight `i`. -/
lemma Eval.annihilate (h : S.Eval i f U) {x : M} (hx : ∀ v, len v = i → S.E v x = 0) : U x = 0 := by
  induction h with
  | zero => rfl
  | add _ _ a b => rw [LinearMap.add_apply,a,b,add_zero]
  | @term w r T ht =>
    obtain ⟨t,c,hl,he,rfl⟩ := ht
    obtain ⟨a,b,rfl,ha⟩ := cut w (len w-i) (by omega)
    rw [len_mul] at hl ha
    have : S.divW (a*b) t = S.divW a t * S.E b := by
      simpa using S.product (u:=a) (v:=b) (s:=t) (t:=0) (by omega) (by simp)
    rw [this,LinearMap.smul_apply,Module.End.mul_apply,hx b (by omega),map_zero,smul_zero]

lemma Eval.agree {s : ℕ} (h : S.Eval (m*s) f U) {x y : M} (hx : p^s • x = p^s • y) : U x = U y := by
  rw [← sub_eq_zero,← map_sub]
  exact h.kills _ (by rw [smul_sub,hx,sub_self])

/-- Division between two factors. If `p^s y` is the value of the right factor at `x` then the
value of `p^{-s} f g` at `x` is the value of `f` at `y`. -/
theorem Eval.cross {s : ℕ} (hf : S.Eval (m*s) f U) (hg : S.Eval (m*s) g V) :
    ∃ T, S.Eval 0 (((p:ℚ)^s)⁻¹ • (f*g)) T ∧ ∀ x y, p^s • y = V x → T x = U y := by
  have hp : (p:ℚ)^s ≠ 0 := pow_ne_zero _ (by exact_mod_cast S.prime.ne_zero)
  have key {w v : FreeMonoid ι} {q r : ℚ} {U V : EndZ M}
      (hu : S.Atom (m*s) w q U) (hv : S.Atom (m*s) v r V) :
      ∃ T, S.Eval 0 (((p:ℚ)^s)⁻¹ • (mon w q*mon v r)) T ∧ ∀ x, ∃ y, p^s • y = V x ∧ T x = U y := by
    obtain ⟨a,c,h1,h2,rfl⟩ := hu
    obtain ⟨b,d,h3,h4,rfl⟩ := hv
    refine ⟨(c*d) • S.divW (w*v) (a+s+b),?_,fun x => ?_⟩
    · rw [mon_mul,smul_mon]
      refine .term ⟨a+s+b,c*d,by rw [len_mul]; simp only [Nat.mul_add]; omega,?_,rfl⟩
      rw [show (p:ℚ)^(a+s+b)*(((p:ℚ)^s)⁻¹*(q*r)) = (p^a*q)*(p^b*r) by
        rw [pow_add,pow_add]; field_simp]
      exact h2.mul h4
    · obtain ⟨y,hy,hy'⟩ := S.split (u:=w) (v:=v) (a:=a) (b:=b) (s:=s) h1 h3 x
      exact ⟨d • y,by rw [smul_comm,hy]; rfl,by
        rw [LinearMap.smul_apply,hy',LinearMap.smul_apply,map_zsmul,mul_smul]⟩
  have step {w : FreeMonoid ι} {q : ℚ} {U : EndZ M} (hu : S.Atom (m*s) w q U) :
      ∃ T, S.Eval 0 (((p:ℚ)^s)⁻¹ • (mon w q*g)) T ∧ ∀ x y, p^s • y = V x → T x = U y := by
    have : ∃ T, S.Eval 0 (((p:ℚ)^s)⁻¹ • (mon w q*g)) T ∧ ∀ x, ∃ y, p^s • y = V x ∧ T x = U y := by
      clear hf
      induction hg with
      | zero => exact ⟨0,by rw [mul_zero,smul_zero]; exact .zero,fun x => ⟨0,by simp⟩⟩
      | add _ _ a b =>
        obtain ⟨T,hT,eT⟩ := a
        obtain ⟨T',hT',eT'⟩ := b
        refine ⟨T+T',by rw [mul_add,smul_add]; exact hT.add hT',fun x => ?_⟩
        obtain ⟨y,h1,h2⟩ := eT x
        obtain ⟨z,h3,h4⟩ := eT' x
        exact ⟨y+z,by rw [smul_add,h1,h3]; rfl,by rw [LinearMap.add_apply,h2,h4,map_add]⟩
      | term hv => exact key hu hv
    obtain ⟨T,hT,h⟩ := this
    refine ⟨T,hT,fun x y hy => ?_⟩
    obtain ⟨z,h1,h2⟩ := h x
    rw [h2]
    exact (Eval.term hu).agree (h1.trans hy.symm)
  induction hf with
  | zero => exact ⟨0,by rw [zero_mul,smul_zero]; exact .zero,fun _ _ _ => rfl⟩
  | add _ _ a b =>
    obtain ⟨T,hT,eT⟩ := a
    obtain ⟨T',hT',eT'⟩ := b
    exact ⟨T+T',by rw [add_mul,smul_add]; exact hT.add hT',fun x y hy => by
      rw [LinearMap.add_apply,eT x y hy,eT' x y hy]; rfl⟩
  | term hu => exact step hu

/-! ### Replacing letters -/

variable {σ : κ → Poly ι} {E' : κ → EndZ M}

lemma eval_lift (h : ∀ a, S.Eval 1 (σ a) (E' a)) (w : FreeMonoid κ) :
    S.Eval (len w) (FreeMonoid.lift σ w) (FreeMonoid.lift E' w) := by
  induction w using FreeMonoid.recOn with
  | h0 => simpa using S.unit
  | ih a w ih =>
    rw [map_mul,map_mul,FreeMonoid.lift_eval_of,FreeMonoid.lift_eval_of,len_mul,len_letter]
    exact (h a).mul ih

/-- The values of polynomials without constant term are again the letters of a system. -/
def derive (S : System ι M p m n) (σ : κ → Poly ι) (E' : κ → EndZ M)
    (h : ∀ a, S.Eval 1 (σ a) (E' a)) : System κ M p m n where
  E := FreeMonoid.lift E'
  prime := S.prime
  pos := S.pos
  exponent := S.exponent
  image w hw x := by
    obtain ⟨y,hy⟩ := ((eval_lift h w).weaken (j:=m*1) (by simpa using hw)).deep x
    exact ⟨y,by simpa using hy⟩
  kill w hw x hx := ((eval_lift h w).weaken (j:=m*1) (by simpa using hw)).kills x (by simpa using hx)

@[simp] lemma derive_letter (h : ∀ a, S.Eval 1 (σ a) (E' a)) (a : κ) :
    (S.derive σ E' h).E (FreeMonoid.of a) = E' a := FreeMonoid.lift_eval_of _ _

/-- Evaluation commutes with substitution, including all divisions. -/
theorem Eval.subst (h : ∀ a, S.Eval 1 (σ a) (E' a)) {F : Poly κ}
    (hF : (S.derive σ E' h).Eval i F U) : S.Eval i (subst σ F) U := by
  induction hF with
  | zero => rw [map_zero]; exact .zero
  | add _ _ x y => rw [map_add]; exact x.add y
  | @term w q T ht =>
    obtain ⟨s,c,hl,he,rfl⟩ := ht
    have hp : (p:ℚ)^s ≠ 0 := pow_ne_zero _ (by exact_mod_cast S.prime.ne_zero)
    obtain ⟨u,v,rfl,hu⟩ := cut w (m*s) (by omega)
    rw [len_mul] at hl
    have hv : m*s ≤ len v := by omega
    obtain ⟨T,hT,eT⟩ := ((eval_lift h u).weaken hu.ge).cross ((eval_lift h v).weaken hv)
    have e : T = (S.derive σ E' h).divW (u*v) s := by
      ext x
      obtain ⟨y,hy⟩ := (S.derive σ E' h).deep v s hv x
      rw [(S.derive σ E' h).atCut hu.ge hv x y hy]
      exact eT x y hy
    rw [← map_mul] at hT
    have hw := eval_lift h (u*v)
    obtain ⟨T',hT'⟩ := hw.scale (q:=((p:ℚ)^s)⁻¹) (t:=s) (j:=i)
      (by rw [mul_inv_cancel₀ hp]; exact one_mem _) (by rw [len_mul]; omega)
    rw [← e,hT.unique hT',subst_mon]
    have := hT'.smul_res he
    rwa [← mul_smul,show (p:ℚ)^s*q*((p:ℚ)^s)⁻¹ = q by field_simp] at this

end System
end
end Flow
