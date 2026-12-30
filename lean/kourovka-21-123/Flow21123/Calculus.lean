import Flow21123.Eval
import Flow21123.Lyndon

/-!
# Exponential and logarithm of small endomorphisms

An endomorphism `T` is *small* if `T^m` maps `M` into `pM` and kills `M[p]`. The truncated
exponential and logarithm series have canonical values on small endomorphisms, and the
Baker–Campbell–Hausdorff and commutator formulas hold with explicit control of denominators.
-/

namespace Flow
noncomputable section
open Finset
open scoped Classical

/-- Standing numerical assumptions: `p` is prime, `1 ≤ m`, `2m ≤ p-1` and `p^n M = 0`. The
inequality `2m ≤ p-1` is what is needed for the series to be defined. -/
structure Base (M : Type*) [AddCommGroup M] (p m n : ℕ) : Prop where
  prime : p.Prime
  pos : 1 ≤ m
  two : 2*m ≤ p-1
  exponent : ∀ x : M, p^n • x = 0

def Small {M : Type*} [AddCommGroup M] (p m : ℕ) (T : EndZ M) : Prop :=
  (∀ x, ∃ y, p • y = (T^m) x) ∧ ∀ x, p • x = 0 → (T^m) x = 0

/-- The degree at which all series are truncated. -/
def top (m n : ℕ) := 2*(m*n)+2

namespace System
variable {ι : Type*} {M : Type*} [AddCommGroup M] {p m n : ℕ} (S : System ι M p m n)
def val (f : Poly ι) : EndZ M := if h : ∃ U, S.Eval 0 f U then h.choose else 0
variable {S} {i j : ℕ} {f : Poly ι} {U V : EndZ M}
lemma Eval.val_eq (h : S.Eval i f U) : S.val f = U := by
  have h' : ∃ U, S.Eval 0 f U := ⟨U,h.weaken (Nat.zero_le _)⟩
  rw [val,dif_pos h']
  exact h'.choose_spec.unique h
lemma Eval.raise (hm : 2*m ≤ p-1) (h : S.Eval j f U) (hf : Adm p i f) : S.Eval i f U := by
  obtain ⟨V,hV⟩ := S.exists_eval hm hf
  exact h.unique hV ▸ hV
end System

namespace Base
variable {M : Type*} [AddCommGroup M] {p m n : ℕ} (B : Base M p m n)

include B in
/-- The numerical inequality behind the division of brackets. It is the only place where the
stronger condition `3m ≤ p+1` is used. -/
lemma balance (hr : 3*m ≤ p+1) {s : ℕ} (hs : 1 ≤ s) : m*(s+1)+m*s ≤ (p-1)*s+2 := by
  have h1 := B.pos
  have h2 := B.two
  obtain ⟨t,rfl⟩ : ∃ t, s = t+1 := ⟨s-1,by omega⟩
  by_cases h5 : 5 ≤ p
  · obtain ⟨q,rfl⟩ : ∃ q, p = q+5 := ⟨p-5,by omega⟩
    rw [show q+5-1 = q+4 by omega]
    nlinarith [Nat.mul_le_mul_right (2*t+3) hr,Nat.zero_le (q*t)]
  · obtain rfl : m = 1 := by omega
    have := Nat.mul_le_mul_right (t+1) h2
    omega

def sys1 (T : EndZ M) (h : Small p m T) : System Unit M p m n where
  E := FreeMonoid.lift fun _ => T
  prime := B.prime
  pos := B.pos
  exponent := B.exponent
  image w hw x := by
    have e (w : FreeMonoid Unit) : FreeMonoid.lift (fun _ => T) w = T^len w := by
      induction w using FreeMonoid.recOn with
      | h0 => simp
      | ih a w ih => rw [map_mul,ih,FreeMonoid.lift_eval_of,len_mul,len_letter,pow_add,pow_one]
    rw [e,← Nat.add_sub_of_le hw,pow_add]
    exact h.1 _
  kill w hw x hx := by
    have e (w : FreeMonoid Unit) : FreeMonoid.lift (fun _ => T) w = T^len w := by
      induction w using FreeMonoid.recOn with
      | h0 => simp
      | ih a w ih => rw [map_mul,ih,FreeMonoid.lift_eval_of,len_mul,len_letter,pow_add,pow_one]
    rw [e,← Nat.add_sub_of_le hw,pow_add]
    exact h.2 _ (by rw [← map_nsmul,hx,map_zero])

/-- `exp T - 1`. -/
def plusV (T : EndZ M) : EndZ M :=
  if h : Small p m T then (B.sys1 T h).val (plusP (top m n) (X ())) else 0
/-- `log (1 + T)`. -/
def logV (T : EndZ M) : EndZ M :=
  if h : Small p m T then (B.sys1 T h).val (logP (top m n) (X ())) else 0
def Exp (T : EndZ M) : EndZ M := 1 + B.plusV T

variable {ι : Type*} {S : System ι M p m n} {f g : Poly ι} {U V T : EndZ M}

lemma small_of_eval (h : S.Eval 1 f U) : Small p m U := by
  have := h.pow m
  exact ⟨fun x => by
      obtain ⟨y,hy⟩ := (this.weaken (j:=m*1) (by simp)).deep x
      exact ⟨y,by simpa using hy⟩,
    fun x hx => (this.weaken (j:=m*1) (by simp)).kills x (by simpa using hx)⟩

lemma eval_X (T : EndZ M) (h : Small p m T) : (B.sys1 T h).Eval 1 (X ()) T := by
  simpa [sys1] using (B.sys1 T h).letter ()

include B in
/-- Longer partial sums have the same values. -/
theorem eval_plus_of {N : ℕ} (hN : 2*(m*n) ≤ N) (h : S.Eval 1 f U) :
    S.Eval 1 (plusP N f) (B.plusV U) := by
  have hs := small_of_eval h
  obtain ⟨V,hV⟩ := (B.sys1 U hs).exists_eval B.two ((Adm.X ()).plusP B.prime N)
  obtain ⟨V',hV'⟩ := (B.sys1 U hs).exists_eval B.two ((Adm.X ()).plusP B.prime (top m n))
  have : V = V' := System.transfer (hV.weaken (Nat.zero_le _)) (hV'.weaken (Nat.zero_le _))
    (plusP_tail (Hi.letter ()) (by omega) (by unfold top; omega))
  rw [plusV,dif_pos hs,hV'.val_eq,← this]
  have := System.Eval.subst (S:=S) (σ:=fun _ : Unit => f) (E':=fun _ => U) (fun _ => h) hV
  rwa [map_plusP,subst_X] at this
include B in
theorem eval_log_of {N : ℕ} (hN : 2*(m*n) ≤ N) (h : S.Eval 1 f U) :
    S.Eval 1 (logP N f) (B.logV U) := by
  have hs := small_of_eval h
  obtain ⟨V,hV⟩ := (B.sys1 U hs).exists_eval B.two ((Adm.X ()).logP B.prime le_rfl N)
  obtain ⟨V',hV'⟩ := (B.sys1 U hs).exists_eval B.two ((Adm.X ()).logP B.prime le_rfl (top m n))
  have : V = V' := System.transfer (hV.weaken (Nat.zero_le _)) (hV'.weaken (Nat.zero_le _))
    (logP_tail (Hi.letter ()) (by omega) (by unfold top; omega))
  rw [logV,dif_pos hs,hV'.val_eq,← this]
  have := System.Eval.subst (S:=S) (σ:=fun _ : Unit => f) (E':=fun _ => U) (fun _ => h) hV
  rwa [map_logP,subst_X] at this

/-- One-variable series may be evaluated in any system in which `f` has value `U`. -/
theorem eval_plus (h : S.Eval 1 f U) :
    S.Eval 1 (plusP (top m n) f) (B.plusV U) := B.eval_plus_of (by unfold top; omega) h
theorem eval_log (h : S.Eval 1 f U) :
    S.Eval 1 (logP (top m n) f) (B.logV U) := B.eval_log_of (by unfold top; omega) h
theorem eval_exp (h : S.Eval 1 f U) :
    S.Eval 0 (expP (top m n) f) (B.Exp U) := by
  rw [expP_eq]; exact S.unit.add ((B.eval_plus h).weaken (by decide))

lemma small_plus (h : Small p m T) : Small p m (B.plusV T) := small_of_eval (B.eval_plus (B.eval_X T h))
lemma small_log (h : Small p m T) : Small p m (B.logV T) := small_of_eval (B.eval_log (B.eval_X T h))

theorem plus_log (h : Small p m T) : B.plusV (B.logV T) = T := by
  have hX := B.eval_X T h
  exact System.transfer ((B.eval_plus (B.eval_log hX)).weaken (Nat.zero_le _))
    (hX.weaken (Nat.zero_le _)) ((exp_log hX.high _).mono (by unfold top; omega))
theorem log_plus (h : Small p m T) : B.logV (B.plusV T) = T := by
  have hX := B.eval_X T h
  exact System.transfer ((B.eval_log (B.eval_plus hX)).weaken (Nat.zero_le _))
    (hX.weaken (Nat.zero_le _)) ((log_exp hX.high _).mono (by unfold top; omega))
theorem Exp_log (h : Small p m T) : B.Exp (B.logV T) = 1 + T := by rw [Exp,B.plus_log h]
theorem log_Exp (h : Small p m T) : B.logV (B.Exp T - 1) = T := by
  rw [Exp,add_sub_cancel_left,B.log_plus h]

include B in
lemma small_zero : Small p m (0 : EndZ M) := by
  have := B.pos
  exact ⟨fun x => ⟨0,by rw [zero_pow (by omega)]; simp⟩,fun x _ => by rw [zero_pow (by omega)]; rfl⟩
lemma Exp_zero : B.Exp 0 = 1 := by
  have h := B.small_zero
  have h0 : (B.sys1 0 h).Eval 1 (0 : Poly Unit) 0 := .zero
  have := B.eval_exp h0
  rw [expP_zero] at this
  exact this.unique (B.sys1 0 h).unit
lemma log_zero : B.logV 0 = 0 := by
  have := B.log_Exp B.small_zero
  rwa [B.Exp_zero,sub_self] at this

/-- Commuting exponentials with commuting formal representatives. -/
lemma Exp_add (hf : S.Eval 1 f U) (hg : S.Eval 1 g V) (hc : Commute f g) :
    B.Exp (U+V) = B.Exp U * B.Exp V :=
  System.transfer (B.eval_exp (hf.add hg)) ((B.eval_exp hf).mul (B.eval_exp hg))
    ((exp_add _ hf.high hg.high hc).mono (by unfold top; omega))
lemma Exp_neg (h : Small p m T) : B.Exp T * B.Exp (-T) = 1 := by
  have hX := B.eval_X T h
  rw [← B.Exp_add hX hX.neg (Commute.neg_right rfl),add_neg_cancel,B.Exp_zero]
include B in
lemma small_nsmul (h : Small p m T) (k : ℕ) : Small p m (k • T) := small_of_eval ((B.eval_X T h).nsmul k)
include B in
lemma small_neg (h : Small p m T) : Small p m (-T) := small_of_eval (B.eval_X T h).neg
lemma Exp_nsmul (h : Small p m T) (k : ℕ) : B.Exp (k • T) = B.Exp T ^ k := by
  have hX := B.eval_X T h
  induction k with
  | zero => rw [zero_smul,B.Exp_zero,pow_zero]
  | succ k ih =>
    rw [succ_nsmul,B.Exp_add (hX.nsmul k) hX (by
      change _ * _ = _ * _; rw [smul_mul_assoc,mul_smul_comm]),ih,pow_succ]

/-- `exp T - 1` is a multiple of `T`. -/
lemma plus_factor (h : Small p m T) : ∃ Z, B.plusV T = Z * T ∧ B.plusV T = T * Z := by
  have hX := B.eval_X T h
  let F : Poly Unit := ∑ i ∈ range (top m n), ((i+1).factorial:ℚ)⁻¹ • (X ())^i
  have hF : Adm p 0 F := Adm.sum fun i _ => by
    have := (Adm.X (p:=p) ()).pow i
    rw [one_mul] at this
    exact this.scale (Zp.recip B.prime (Nat.factorial_ne_zero _))
      (by have := budget B.prime (Nat.succ_pos i); simp only [Nat.succ_eq_add_one] at this; omega)
  obtain ⟨Z,hZ⟩ := (B.sys1 T h).exists_eval B.two hF
  have e : plusP (top m n) (X ()) = F * X () := by
    simp only [plusP,expTerm,F,sum_mul,smul_mul_assoc,← pow_succ]
  have e' : plusP (top m n) (X ()) = X () * F := by
    simp only [plusP,expTerm,F,mul_sum,mul_smul_comm,← pow_succ']
  exact ⟨Z,(B.eval_plus hX).unique (i:=1) (j:=0+1) (by rw [e]; exact hZ.mul hX),
    (B.eval_plus hX).unique (i:=1) (j:=1+0) (by rw [e']; exact hX.mul hZ)⟩
lemma log_factor (h : Small p m T) : ∃ Z, B.logV T = Z * T ∧ B.logV T = T * Z := by
  have hX := B.eval_X T h
  let F : Poly Unit := ∑ i ∈ range (top m n), ((-1)^i*((i+1:ℕ):ℚ)⁻¹) • (X ())^i
  have hF : Adm p 0 F := Adm.sum fun i _ => by
    have := (Adm.X (p:=p) ()).pow i
    rw [one_mul] at this
    refine this.scale (t:=padicValNat p (i+1)) (by
      rw [mul_left_comm]
      exact mul_mem (pow_mem (neg_mem (one_mem _)) _) (Zp.recip B.prime (Nat.succ_ne_zero i))) ?_
    have h1 := Nat.mul_le_mul_left (p-1) (val_le B.prime (Nat.succ_pos i))
    have h2 := budget B.prime (Nat.succ_pos i)
    simp only [Nat.succ_eq_add_one] at h1 h2; omega
  obtain ⟨Z,hZ⟩ := (B.sys1 T h).exists_eval B.two hF
  have e : logP (top m n) (X ()) = F * X () := by
    simp only [logP,logTerm,F,sum_mul,smul_mul_assoc,← pow_succ]
  have e' : logP (top m n) (X ()) = X () * F := by
    simp only [logP,logTerm,F,mul_sum,mul_smul_comm,← pow_succ']
  exact ⟨Z,(B.eval_log hX).unique (i:=1) (j:=0+1) (by rw [e]; exact hZ.mul hX),
    (B.eval_log hX).unique (i:=1) (j:=1+0) (by rw [e']; exact hX.mul hZ)⟩

/-- `log(1+T)` and `T` kill the same vectors. -/
lemma log_eq_zero (h : Small p m T) (x : M) : B.logV T x = 0 ↔ T x = 0 := by
  constructor
  · intro hx
    obtain ⟨Z,hZ,-⟩ := B.plus_factor (B.small_log h)
    rw [B.plus_log h] at hZ
    rw [hZ,Module.End.mul_apply,hx,map_zero]
  · intro hx
    obtain ⟨Z,hZ,-⟩ := B.log_factor h
    rw [hZ,Module.End.mul_apply,hx,map_zero]

lemma plus_eq_zero (h : Small p m T) (x : M) : B.plusV T x = 0 ↔ T x = 0 := by
  rw [← B.log_eq_zero (B.small_plus h),B.log_plus h]

end Base

/-! ## Intertwining maps

An additive map which intertwines the letters of two systems intertwines all values. The two
modules may have different exponents. -/

namespace System
variable {ι : Type*} {M M' : Type*} [AddCommGroup M] [AddCommGroup M'] {p m n n' : ℕ}
  {S : System ι M p m n} {S' : System ι M' p m n'} {F : M →+ M'}

theorem Eval.intertwine (hF : ∀ a x, F (S.E (FreeMonoid.of a) x) = S'.E (FreeMonoid.of a) (F x))
    {i j : ℕ} {f : Poly ι} {U : EndZ M} {U' : EndZ M'} (h : S.Eval i f U) (h' : S'.Eval j f U')
    (x : M) : F (U x) = U' (F x) := by
  have hw (w : FreeMonoid ι) : ∀ x, F (S.E w x) = S'.E w (F x) := by
    induction w using FreeMonoid.recOn with
    | h0 => intro x; simp
    | ih a w ih => intro x; rw [map_mul,map_mul,Module.End.mul_apply,Module.End.mul_apply,hF,ih]
  suffices H : ∃ V, S'.Eval 0 f V ∧ ∀ x, F (U x) = V (F x) by
    obtain ⟨V,hV,e⟩ := H
    rw [e x,hV.unique h']
  clear h'
  induction h with
  | zero => exact ⟨0,.zero,fun x => by simp⟩
  | add _ _ a b =>
    obtain ⟨V,hV,e⟩ := a
    obtain ⟨W,hW,e'⟩ := b
    exact ⟨V+W,hV.add hW,fun x => by simp only [LinearMap.add_apply,map_add,e,e']⟩
  | @term w q T ht =>
    obtain ⟨s,c,hl,he,rfl⟩ := ht
    have hq : (p:ℚ)^s*q ∈ Zp p := by
      obtain ⟨u,t,hu,h⟩ := he
      exact ⟨u,p^n*t+c*u,hu,by push_cast; linear_combination h⟩
    obtain ⟨d,hd⟩ := Res.exists_of hq (n+n')
    have weaken {k : ℕ} (hk : k ≤ n+n') : Res p k ((p:ℚ)^s*q) d := by
      obtain ⟨u,t,hu,h⟩ := hd
      refine ⟨u,p^(n+n'-k)*t,hu,?_⟩
      rw [h]; push_cast
      rw [← mul_assoc,← pow_add,Nat.add_sub_of_le hk]
    refine ⟨_,.term ⟨s,d,by omega,weaken (by omega),rfl⟩,fun x => ?_⟩
    rw [S.res_eq he (weaken (by omega))]
    simp only [LinearMap.smul_apply,map_zsmul]
    congr 1
    obtain ⟨u,v,rfl,hu⟩ := cut w (m*s) (by omega)
    rw [len_mul] at hl
    have hv : m*s ≤ len v := by omega
    obtain ⟨y,hy⟩ := S.deep v s hv x
    rw [S.atCut hu.ge hv x y hy,hw]
    exact (S'.atCut hu.ge hv _ _ (by rw [← map_nsmul,hy,hw])).symm

end System

namespace Base
variable {M M' : Type*} [AddCommGroup M] [AddCommGroup M'] {p m n n' : ℕ}
  (B : Base M p m n) (B' : Base M' p m n') {F : M →+ M'} {T : EndZ M} {T' : EndZ M'}

lemma plus_intertwine (h : Small p m T) (h' : Small p m T') (hF : ∀ x, F (T x) = T' (F x)) (x : M) :
    F (B.plusV T x) = B'.plusV T' (F x) :=
  (B.eval_plus_of (N:=2*(m*n)+2*(m*n')) (by omega) (B.eval_X T h)).intertwine (S:=B.sys1 T h)
    (S':=B'.sys1 T' h') (by intro _ x; simpa [sys1] using hF x)
    (B'.eval_plus_of (by omega) (B'.eval_X T' h')) x
lemma log_intertwine (h : Small p m T) (h' : Small p m T') (hF : ∀ x, F (T x) = T' (F x)) (x : M) :
    F (B.logV T x) = B'.logV T' (F x) :=
  (B.eval_log_of (N:=2*(m*n)+2*(m*n')) (by omega) (B.eval_X T h)).intertwine (S:=B.sys1 T h)
    (S':=B'.sys1 T' h') (by intro _ x; simpa [sys1] using hF x)
    (B'.eval_log_of (by omega) (B'.eval_X T' h')) x

/-! ## Single terms of the series -/

/-- The value of `d⁻¹ T^j` computed from any available root. The position of the division only
has to leave `m·v_p(d)` operators on the left. -/
theorem term_value (h : Small p m T) {d j : ℕ} (hd : 0 < d) (hj : 2*(m*padicValNat p d) ≤ j)
    {Y : EndZ M} {k : ℕ} (hY : (B.sys1 T h).Eval k ((d:ℚ)⁻¹ • (X ())^j) Y) {x y : M} {i : ℕ}
    (hi : i + m*padicValNat p d ≤ j) (hy : p^padicValNat p d • y = (T^i) x) :
    (d / p^padicValNat p d) • Y x = (T^(j-i)) y := by
  haveI : Fact p.Prime := ⟨B.prime⟩
  set s := padicValNat p d with hs
  have hX := B.eval_X T h
  have hp (k : ℕ) : (p:ℚ)^k ≠ 0 := pow_ne_zero _ (by exact_mod_cast B.prime.ne_zero)
  -- first move the root to a position with enough letters on both sides
  have key {i : ℕ} {y : M} (h1 : m*s ≤ i) (hi : i + m*s ≤ j) (hy : p^s • y = (T^i) x) :
      (d / p^s) • Y x = (T^(j-i)) y := by
    obtain ⟨Z,hZ,eZ⟩ := ((hX.pow (j-i)).weaken (by omega : m*s ≤ j-i)).cross ((hX.pow i).weaken h1)
    rw [← eZ x y hy,← LinearMap.smul_apply]
    congr 1
    refine (hY.nsmul (d/p^s)).unique (j:=0) ?_
    convert hZ using 1
    rw [← pow_add,Nat.sub_add_cancel (by omega),← mul_smul]
    congr 1
    have hdiv : p^s ∣ d := pow_padicValNat_dvd
    have e : (d:ℚ) = ((d/p^s:ℕ):ℚ)*p^s := by exact_mod_cast (Nat.div_mul_cancel hdiv).symm
    have h0 : ((d/p^s:ℕ):ℚ) ≠ 0 := by
      intro h; rw [h,zero_mul] at e
      have : d = 0 := by exact_mod_cast e
      omega
    rw [e,mul_inv,← mul_assoc,mul_inv_cancel₀ h0,one_mul]
  by_cases h1 : m*s ≤ i
  · exact key h1 hi hy
  · have h2 := key (i:=m*s) (y:=(T^(m*s-i)) y) le_rfl (by omega) (by
      rw [← map_nsmul,hy,← Module.End.mul_apply,← pow_add,Nat.sub_add_cancel (by omega)])
    rw [h2,← Module.End.mul_apply,← pow_add]
    congr 2; omega

end Base
end
end Flow
