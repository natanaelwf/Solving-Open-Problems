import Flow21123.Series

/-!
# Divisions by a map `pA → A`

In the source the division by `p` is a map `d : pA → A` with `p d(x) = x`, applied to intermediate
results. A calculation with multiplications and divisions is legal if each division is applied to
an element of `pA`. All legal calculations give the terms of the canonical series, provided that
enough multiplications follow the last division.
-/

namespace Flow
noncomputable section
open Finset
variable {A : Type*} [AddCommGroup A] {p m n : ℕ}

/-- The set `pA`. -/
abbrev Domain (p : ℕ) (A : Type*) [AddCommGroup A] := {x : A // ∃ y : A, p • y = x}
/-- `d` is a right inverse of multiplication by `p`, defined on `pA` only. -/
def Pullback (p : ℕ) (d : Domain p A → A) : Prop := ∀ x, p • d x = x.1

/-- `Calc T d i s x y`: starting from `x`, a sequence of `i` applications of `T` and `s`
applications of `d`, in some order, is defined and gives `y`. -/
inductive Calc (T : Module.End ℤ A) (d : Domain p A → A) : ℕ → ℕ → A → A → Prop
  | start (x : A) : Calc T d 0 0 x x
  | mul {i s : ℕ} {x y : A} : Calc T d i s x y → Calc T d (i+1) s x (T y)
  | div {i s : ℕ} {x : A} (y : Domain p A) : Calc T d i s x y.1 → Calc T d i (s+1) x (d y)

lemma Calc.correct {T : Module.End ℤ A} {d : Domain p A → A} (hd : Pullback p d) {i s : ℕ} {x y : A}
    (h : Calc T d i s x y) : p^s • y = (T^i) x := by
  induction h with
  | start => simp
  | mul _ ih => rw [← map_nsmul,ih,pow_succ',Module.End.mul_apply]
  | div y _ ih => rw [pow_succ,mul_smul,hd,ih]
/-- The last step of a calculation without multiplications. -/
lemma Calc.last {T : Module.End ℤ A} {d : Domain p A → A} {i s : ℕ} {x y : A}
    (h : Calc T d i s x y) (hi : i = 0) :
    (s = 0 ∧ y = x) ∨ ∃ (r : ℕ) (u : Domain p A), s = r+1 ∧ Calc T d 0 r x u.1 ∧ y = d u := by
  cases h with
  | start => exact Or.inl ⟨rfl,rfl⟩
  | mul => omega
  | div u hu => subst hi; exact Or.inr ⟨_,u,rfl,hu,rfl⟩
lemma Calc.muls {T : Module.End ℤ A} {d : Domain p A → A} {i s : ℕ} {x y : A}
    (h : Calc T d i s x y) (k : ℕ) : Calc T d (i+k) s x ((T^k) y) := by
  induction k with
  | zero => exact h
  | succ k ih => rw [pow_succ',Module.End.mul_apply]; exact ih.mul

/-- The term of degree `j`: a legal calculation with `i` multiplications and `v_p(j!)` divisions
is followed by `j-1-i ≥ m v_p(j!)` multiplications and by the multiplication with an integer `z j`
which is inverse to `j!/p^{v_p(j!)}` modulo `p^n`. -/
def Term (P : Product A) (p m : ℕ) (d : Domain p A → A) (z : ℕ → ℤ) (a x : A) (j : ℕ) (v : A) : Prop :=
  ∃ i y, i + m * val p j ≤ j-1 ∧ Calc (P.L a) d i (val p j) x y ∧ v = z j • (P.L a ^ (j-1-i)) y

/-- `z j` is inverse to the prime-to-`p` part of `j!` modulo `p^n`. -/
def Units (p n : ℕ) (z : ℕ → ℤ) : Prop :=
  ∀ j, 0 < j → (z j : ZMod (p^n)) * ((j.factorial / p^val p j : ℕ) : ZMod (p^n)) = 1

/-- The first multiplication, on the adjoined unit (`none`) or on an element of `A`. -/
def initial (P : Product A) (a : A) : Option A → A
  | none => a
  | some b => P.L a b

/-- All terms of both series. -/
def Terms (P : Product A) (p m : ℕ) (d : Domain p A → A) (z : ℕ → ℤ) (T : A → Option A → ℕ → A) :=
  ∀ a b j, 0 < j → Term P p m d z a (initial P a b) j (T a b j)

/-- The literal formula `σ_j L_a^{j-ms} (p⁻¹)^s L_a^{ms}` of degree `j` with `s = v_p(j!)`: after the first
multiplication follow `ms - 1` multiplications, `s` consecutive divisions by `d` and `j - ms`
multiplications. -/
def Literal (P : Product A) (p m : ℕ) (d : Domain p A → A) (z : ℕ → ℤ) (a x : A) (j : ℕ) (v : A) : Prop :=
  if val p j = 0 then v = z j • (P.L a ^ (j-1)) x
  else ∃ y, Calc 0 d 0 (val p j) ((P.L a ^ (m * val p j - 1)) x) y ∧
    v = z j • (P.L a ^ (j - m * val p j)) y

lemma units_exist (hp : p.Prime) (n : ℕ) : ∃ z, Units p n z := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hc (j : ℕ) : IsCoprime ((j.factorial / p^val p j : ℕ) : ℤ) ((p^n : ℕ) : ℤ) := by
    refine Nat.isCoprime_iff_coprime.mpr (Nat.Coprime.pow_right n (Nat.Coprime.symm ?_))
    have hd : p^val p j ∣ j.factorial := pow_padicValNat_dvd
    rw [hp.coprime_iff_not_dvd,Nat.dvd_div_iff_mul_dvd hd,← pow_succ]
    exact pow_succ_padicValNat_not_dvd (Nat.factorial_ne_zero j)
  choose u v huv using hc
  refine ⟨u,fun j _ => ?_⟩
  have h := congrArg (Int.cast (R:=ZMod (p^n))) (huv j)
  rw [Int.cast_add,Int.cast_mul,Int.cast_mul,Int.cast_natCast,Int.cast_natCast,ZMod.natCast_self,
    mul_zero,add_zero,Int.cast_one] at h
  exact h

namespace Defined
variable {P : Product A} (D : Defined P p m n)

lemma unit_smul (D : Defined P p m n) {z : ℕ → ℤ} (hz : Units p n z) {j : ℕ} (hj : 0 < j) (x : A) :
    (j.factorial / p^val p j) • z j • x = x := by
  letI := AddCommGroup.zmodModule D.exponent
  rw [smul_comm,← Int.cast_smul_eq_zsmul (ZMod (p^n)),← Nat.cast_smul_eq_nsmul (ZMod (p^n)),
    ← mul_smul,hz j hj,one_smul]

lemma term_allowed (D : Defined P p m n) {d : Domain p A → A} (hd : Pullback p d) {z : ℕ → ℤ}
    (hz : Units p n z) {a x v : A} {j : ℕ} (hj : 0 < j) (h : Term P p m d z a x j v) :
    Allowed P p m (val p) a x j v := by
  obtain ⟨i,y,h1,h2,rfl⟩ := h
  exact ⟨i,y,h1,h2.correct hd,D.unit_smul hz hj _⟩

/-- **Every legal choice gives the canonical sums.** -/
theorem terms_sum (D : Defined P p m n) {d : Domain p A → A} (hd : Pullback p d) {z : ℕ → ℤ}
    (hz : Units p n z) {T : A → Option A → ℕ → A} (hT : Terms P p m d z T) {k : ℕ}
    (hk : 2*(m*n) ≤ k) (a b : A) :
    (∑ i ∈ range k, T a none (i+1)) = D.W a ∧ (∑ i ∈ range k, T a (some b) (i+1)) = D.V a b := by
  constructor
  · rw [D.sum_terms (D.Λ_pt a) (fun j hj => D.term_allowed hd hz hj (hT a none j hj)) hk]
    exact sub_zero _
  · rw [D.sum_terms (D.Λ_vec a b) (fun j hj => D.term_allowed hd hz hj (hT a (some b) j hj)) hk]
    rfl

lemma power_word (a : A) (k : ℕ) : word P.L (List.replicate k a) = P.L a ^ k := by
  rw [word,List.map_replicate,List.prod_replicate]
lemma power_dvd (D : Defined P p m n) (a x : A) : ∃ y, p • y = (P.L a ^ (m-1)) x := by
  rw [← power_word]
  exact D.bounds.range _ x (by rw [List.length_replicate]; have := D.pos; omega)
lemma power_dvd' (D : Defined P p m n) (a x : A) : ∃ y, p • y = (P.L a ^ m) x := by
  obtain ⟨y,hy⟩ := D.power_dvd a (P.L a x)
  exact ⟨y,by rw [hy,← Module.End.mul_apply,← pow_succ,Nat.sub_add_cancel D.pos]⟩

/-- **Division after each block of `m` multiplications is always legal**, for every `d`. -/
theorem block (D : Defined P p m n) (d : Domain p A → A) (a x : A) {s : ℕ} (hs : 0 < s) :
    ∃ y, Calc (P.L a) d (m*s-1) s x y := by
  obtain ⟨s,rfl⟩ : ∃ t, s = t+1 := ⟨s-1,by omega⟩
  clear hs
  induction s with
  | zero =>
    have h := (Calc.start (d:=d) (T:=P.L a) x).muls (m-1)
    rw [zero_add] at h
    exact ⟨_,by simpa using Calc.div ⟨_,D.power_dvd a x⟩ h⟩
  | succ s ih =>
    obtain ⟨y,hy⟩ := ih
    have h := Calc.div ⟨_,D.power_dvd' a y⟩ (hy.muls m)
    have hp := D.pos
    have h1 : 0 < m*(s+1) := Nat.mul_pos hp (Nat.succ_pos s)
    rw [show m*(s+1)-1+m = m*(s+1+1)-1 by rw [Nat.mul_succ m (s+1)]; omega] at h
    exact ⟨_,h⟩

/-- For every `d` there are legal choices of all the terms. -/
theorem terms_legal (D : Defined P p m n) (d : Domain p A → A) (z : ℕ → ℤ) :
    ∃ T, Terms P p m d z T := by
  have h (a : A) (b : Option A) (j : ℕ) : ∃ v, 0 < j → Term P p m d z a (initial P a b) j v := by
    by_cases hj : 0 < j
    · have h1 := two_val D.toBase hj
      rcases Nat.eq_zero_or_pos (val p j) with h0|h0
      · exact ⟨_,fun _ => ⟨0,_,by rw [h0]; omega,by rw [h0]; exact .start _,rfl⟩⟩
      · obtain ⟨y,hy⟩ := D.block d a (initial P a b) h0
        exact ⟨_,fun _ => ⟨_,y,by omega,hy,rfl⟩⟩
    · exact ⟨0,fun h => absurd h hj⟩
  choose T hT using h
  exact ⟨T,hT⟩
end Defined

/-! ### Consecutive divisions -/

/-- If `p^n A = 0`, there is a map `d` with `d(p^{i+1}A) ⊆ p^i A` for all `i`. -/
theorem compatible_exists (h : ∀ x : A, p^n • x = 0) : ∃ d : Domain p A → A, Pullback p d ∧
    ∀ i (x : Domain p A), (∃ y, p^(i+1) • y = x.1) → ∃ y, p^i • y = d x := by
  classical
  have key (x : Domain p A) : ∃ v, p • v = x.1 ∧
      ∀ i, (∃ y, p^(i+1) • y = x.1) → ∃ y, p^i • y = v := by
    by_cases hx : x.1 = 0
    · exact ⟨0,by rw [hx,smul_zero],fun i _ => ⟨0,smul_zero _⟩⟩
    · have hb (i : ℕ) (hi : ∃ y : A, p^(i+1) • y = x.1) : i ≤ n := by
        by_contra hlt
        obtain ⟨y,hy⟩ := hi
        exact hx (by rw [← hy,show i+1 = n+(i+1-n) by omega,pow_add,mul_comm,mul_smul,h,smul_zero])
      have h0 : ∃ y : A, p^(0+1) • y = x.1 := by simpa using x.2
      obtain ⟨y,hy⟩ := Nat.findGreatest_spec (P:=fun i => ∃ y : A, p^(i+1) • y = x.1) (Nat.zero_le n) h0
      refine ⟨p^(Nat.findGreatest (fun i => ∃ y : A, p^(i+1) • y = x.1) n) • y,
        by rw [← mul_smul,← pow_succ']; exact hy,fun i hi => ?_⟩
      have hle := Nat.le_findGreatest (P:=fun i => ∃ y : A, p^(i+1) • y = x.1) (hb i hi) hi
      exact ⟨_,by rw [← mul_smul,← pow_add,Nat.add_sub_of_le hle]⟩
  choose d hd using key
  exact ⟨d,fun x => (hd x).1,fun i x => (hd x).2 i⟩

/-- Consecutive divisions starting at an element of `p^s A`. -/
lemma Calc.consecutive {d : Domain p A → A} (hd : ∀ i (x : Domain p A), (∃ y, p^(i+1) • y = x.1) → ∃ y, p^i • y = d x)
    {T : Module.End ℤ A} {i r : ℕ} {x₀ x : A} (s : ℕ) (h : Calc T d i r x₀ x) (hx : ∃ y, p^s • y = x) :
    ∃ y, Calc T d i (r+s) x₀ y := by
  induction s generalizing r x with
  | zero => exact ⟨x,h⟩
  | succ s ih =>
    have hx' : ∃ y : A, p • y = x := by
      obtain ⟨y,rfl⟩ := hx; exact ⟨p^s • y,by rw [← mul_smul,← pow_succ']⟩
    obtain ⟨y,hy⟩ := ih (Calc.div ⟨x,hx'⟩ h) (hd s ⟨x,hx'⟩ hx)
    exact ⟨y,by rwa [show r+(s+1) = r+1+s by omega]⟩

namespace Defined
variable {P : Product A}

/-- **For a suitable `d` all consecutive divisions are legal.** -/
theorem consecutive (D : Defined P p m n) : ∃ d : Domain p A → A, Pullback p d ∧
    ∀ (z : ℕ → ℤ) (a x : A) (j : ℕ), ∃ v, Literal P p m d z a x j v := by
  obtain ⟨d,hd,hc⟩ := compatible_exists D.exponent
  refine ⟨d,hd,fun z a x j => ?_⟩
  unfold Literal
  split
  · exact ⟨_,rfl⟩
  · rename_i h0
    obtain ⟨y,hy⟩ := D.block d a x (Nat.pos_of_ne_zero h0)
    obtain ⟨u,hu⟩ := Calc.consecutive hc (val p j) (Calc.start (T:=0) _) ⟨y,hy.correct hd⟩
    exact ⟨_,u,by simpa using hu,rfl⟩

/-- The literal formula, when its divisions are legal, is one of the terms considered above. -/
theorem literal (D : Defined P p m n) {d : Domain p A → A} {z : ℕ → ℤ} {a x v : A} {j : ℕ} (hj : 0 < j)
    (h : Literal P p m d z a x j v) : Term P p m d z a x j v := by
  have h1 := two_val D.toBase hj
  unfold Literal at h
  split at h
  · rename_i h0
    exact ⟨0,x,by rw [h0]; omega,by rw [h0]; exact .start x,by rw [Nat.sub_zero]; exact h⟩
  · rename_i h0
    obtain ⟨y,hy,rfl⟩ := h
    have hpos := Nat.mul_pos D.pos (Nat.pos_of_ne_zero h0)
    have aux {i s : ℕ} {u v : A} (h : Calc 0 d i s u v) (hi : i = 0) {k : ℕ}
        (h' : Calc (P.L a) d k 0 x u) : Calc (P.L a) d k s x v := by
      induction h with
      | start => exact h'
      | mul => omega
      | div y _ ih => exact .div y (ih hi h')
    have h2 := (Calc.start (T:=P.L a) (d:=d) x).muls (m * val p j - 1)
    rw [zero_add] at h2
    exact ⟨m * val p j - 1,y,by omega,aux hy rfl h2,by
      rw [show j-1-(m * val p j - 1) = j - m * val p j by omega]⟩
end Defined

/-! ### The domain of consecutive divisions -/

namespace Mixed
/-- The coefficients of the example. -/
abbrev R (p : ℕ) := ZMod (p^(2*p))
abbrev B (p : ℕ) := ZMod p × R p

/-- The product `x · y = (0, p x₂ y₂)`. -/
def prod (p : ℕ) : Product (B p) := ofProduct (fun x y => (0,p*x.2*y.2))
  (fun x y z => by ext <;> simp; ring) (fun x y z => by ext <;> simp; ring)
  (fun x y z => by ext <;> simp; ring)
lemma L (p : ℕ) (x y : B p) : (prod p).L x y = (0,p*x.2*y.2) := rfl
lemma power (p k : ℕ) (c : R p) : ((prod p).L (0,1) ^ k) (0,c) = (0,(p:R p)^k*c) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ' ((prod p).L (0,1)),Module.End.mul_apply,ih,L]
    refine Prod.ext rfl ?_
    change (p:R p) * 1 * (p^k*c) = p^(k+1)*c
    ring
lemma smul_mk (p k : ℕ) (a : ZMod p) (c : R p) : k • ((a,c) : B p) = ((k:ZMod p)*a,(k:R p)*c) := by
  rw [Prod.smul_mk,nsmul_eq_mul,nsmul_eq_mul]

lemma ne (hp : p.Prime) {k : ℕ} (hk : k < 2*p) : (p:R p)^k ≠ 0 := by
  rw [← Nat.cast_pow,Ne,ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt (pow_pos hp.pos _) (Nat.pow_lt_pow_right hp.one_lt hk)

lemma defined (hp : p.Prime) (hm : 2 ≤ m) (h2 : 2*m ≤ p-1) : Defined (prod p) p m (2*p) where
  prime := hp
  pos := by omega
  two := h2
  exponent x := by
    have h1 : p^(2*p) • x.1 = 0 := by
      rw [nsmul_eq_mul]; push_cast; rw [ZMod.natCast_self,_root_.zero_pow (by have := hp.pos; omega),zero_mul]
    have h2 : p^(2*p) • x.2 = 0 := by rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul]
    exact Prod.ext h1 h2
  bounds := by
    refine Bounds.mono (by decide) ?_ hm
    rw [bounds_iff (by decide)]
    constructor
    · intro w x hw
      match w with
      | [a] => exact ⟨(0,a.2*x.2),by rw [word_cons,word_nil,mul_one,L]; ext <;> simp [mul_assoc]⟩
      | [] | _::_::_ => simp at hw
    · intro w x hw hx
      have h : (p:R p) * x.2 = 0 := by
        have h1 : p • x.2 = 0 := congrArg Prod.snd hx
        rwa [nsmul_eq_mul] at h1
      match w with
      | [a,b] =>
        rw [word_cons,word_cons,word_nil,mul_one,Module.End.mul_apply,L,L]
        refine Prod.ext rfl ?_
        change (p:R p) * a.2 * (p * b.2 * x.2) = 0
        linear_combination (p:R p) * a.2 * b.2 * h
      | [] | [_] | _::_::_::_ => simp at hw

/-- **Consecutive divisions can fail**, even for `d(0) = 0` and on a nonzero argument. The
corresponding term of the series is not zero. -/
theorem failure (hp : p.Prime) (hm : 2 ≤ m) (h2 : 2*m ≤ p-1) :
    ∃ d : Domain p (B p) → B p, Pullback p d ∧ (∀ x, x.1 = 0 → d x = 0) ∧
      (∀ z v, ¬ Literal (prod p) p m d z (0,1) (0,1) (2*p) v) ∧
      ∃ y, p^val p (2*p) • y = ((prod p).L (0,1) ^ (m*val p (2*p)-1)) (0,1) ∧
        ((prod p).L (0,1) ^ (2*p-m*val p (2*p))) y ≠ 0 := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  have hv : val p (2*p) = 2 := by
    have h1 := padicValNat_factorial_mul (p:=p) 2
    have h3 : padicValNat p (Nat.factorial 2) = 0 := padicValNat.eq_zero_of_not_dvd fun h => by
      have := Nat.le_of_dvd (by decide) h
      simp [Nat.factorial] at this; omega
    rw [val,mul_comm,h1,h3]
  have split (x : Domain p (B p)) : ∃ c : R p, p • ((1,c) : B p) = x.1 := by
    obtain ⟨⟨a,c⟩,h⟩ := x.2
    refine ⟨c,?_⟩
    rw [← h,smul_mk,smul_mk,ZMod.natCast_self,zero_mul,zero_mul]
  choose e he using split
  let d : Domain p (B p) → B p := fun x => if x.1 = 0 then 0 else (1,e x)
  have hd : Pullback p d := by
    intro x
    by_cases h : x.1 = 0
    · simp [d,h]
    · simp only [d,if_neg h]; exact he x
  have hx : ((prod p).L (0,1) ^ (m*2-1)) (0,1) ≠ 0 := by
    rw [power,mul_one]; intro h; exact ne hp (by omega) (congrArg Prod.snd h)
  refine ⟨d,hd,fun x h => by simp [d,h],?_,(0,(p:R p)^(m*2-3)),?_,?_⟩
  · intro z v h
    rw [Literal,if_neg (by rw [hv]; decide)] at h
    obtain ⟨y,hy,-⟩ := h
    rw [hv] at hy
    rcases hy.last rfl with ⟨h0,-⟩|⟨r,u,hr,hu,-⟩
    · exact absurd h0 (by decide)
    obtain rfl : r = 1 := by omega
    rcases hu.last rfl with ⟨h0,-⟩|⟨r,w,hr,hw,hu'⟩
    · exact absurd h0 (by decide)
    obtain rfl : r = 0 := by omega
    rcases hw.last rfl with ⟨-,hw'⟩|⟨r,_,hr,_⟩
    · -- the first quotient has first coordinate one, hence does not lie in `pA`
      have h1 : u.1 = (1,e w) := by
        rw [hu']; simp only [d]; rw [if_neg (by rw [hw']; exact hx)]
      obtain ⟨⟨a,c⟩,ha⟩ := u.2
      rw [h1,smul_mk,ZMod.natCast_self,zero_mul] at ha
      exact zero_ne_one (congrArg Prod.fst ha)
    · exact absurd hr (by omega)
  · rw [hv,power,smul_mk,mul_zero,mul_one]
    push_cast
    rw [← pow_add,show 2+(m*2-3) = m*2-1 by omega]
  · rw [hv,power,← pow_add]
    intro h; exact ne hp (by omega) (congrArg Prod.snd h)
end Mixed

end
end Flow
