import Flow21123.Structure
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Test rings of rank two

On `(ℤ/p^N)²` the products `a · b = p^h a₁ (ε b₁, b₂)`, `ε ∈ {0,1}`, are pre-Lie products which
satisfy both length conditions for every `m ≥ 2`. The two series can be computed for arbitrary
numbers of divisions, in terms of one polynomial.
-/

namespace Flow

/-- The admissible terms for a larger `m` are admissible for a smaller one. -/
lemma Flexible.weaken {A : Type*} [AddCommGroup A] {P : Product A} {p m k : ℕ} {r t : ℕ → ℕ}
    {W : A → A} {V : A → A → A} (h : Flexible P p m r t W V) (hk : k ≤ m) :
    Flexible P p k r t W V := by
  obtain ⟨B,C,hB,hC,hN⟩ := h
  have aux {r : ℕ → ℕ} {a x z : A} {j : ℕ} (h : Allowed P p m r a x j z) : Allowed P p k r a x j z := by
    obtain ⟨i,y,h1,h2⟩ := h
    exact ⟨i,y,(Nat.add_le_add_left (Nat.mul_le_mul_right _ hk) _).trans h1,h2⟩
  exact ⟨B,C,fun a j hj => aux (hB a j hj),fun a b j hj => aux (hC a b j hj),hN⟩

lemma Flexible.congr {A : Type*} [AddCommGroup A] {P : Product A} {p m : ℕ} {r t r' t' : ℕ → ℕ}
    {W : A → A} {V : A → A → A} (h : Flexible P p m r t W V) (hr : ∀ j, 0 < j → r j = r' j)
    (ht : ∀ j, 0 < j → t j = t' j) : Flexible P p m r' t' W V := by
  obtain ⟨B,C,hB,hC,hN⟩ := h
  exact ⟨B,C,fun a j hj => by simpa only [Allowed,hr j hj] using hB a j hj,
    fun a b j hj => by simpa only [Allowed,ht j hj] using hC a b j hj,hN⟩

/-- The bound on the number of divisions which follows from the existence of admissible terms. -/
def Fits (r : ℕ → ℕ) : Prop := ∀ j, 0 < j → 2 * r j ≤ j-1

lemma Flexible.fits {A : Type*} [AddCommGroup A] {P : Product A} {p : ℕ} {r t : ℕ → ℕ}
    {W : A → A} {V : A → A → A} (h : Flexible P p 2 r t W V) : Fits r ∧ Fits t := by
  obtain ⟨B,C,hB,hC,_⟩ := h
  constructor
  · intro j hj
    obtain ⟨_,_,h,_⟩ := hB 0 j hj
    omega
  · intro j hj
    obtain ⟨_,_,h,_⟩ := hC 0 0 j hj
    omega

namespace Test
noncomputable section
open Finset

abbrev R (p N : ℕ) := ZMod (p^N)
abbrev A (p N : ℕ) := R p N × R p N
variable {p N h : ℕ} {b : Bool}

/-- `t · (ε x₁, x₂)`. -/
def act (b : Bool) (t : R p N) (x : A p N) : A p N := (if b then t * x.1 else 0, t * x.2)

lemma compose (b : Bool) (s t : R p N) (x : A p N) : act b s (act b t x) = act b (s*t) x := by
  cases b <;> simp [act,mul_assoc]
lemma scalar (b : Bool) (s : R p N) (x : A p N) (k : ℕ) : k • act b s x = act b ((k:R p N)*s) x := by
  cases b <;> ext <;> simp [act,nsmul_eq_mul,mul_assoc]
lemma act_smul (b : Bool) (s : R p N) (x : A p N) (k : ℕ) : act b s (k • x) = k • act b s x := by
  cases b <;> ext <;> simp [act,nsmul_eq_mul] <;> ring
lemma act_add (b : Bool) (s : R p N) (x y : A p N) : act b s (x+y) = act b s x + act b s y := by
  cases b <;> ext <;> simp [act] <;> ring

/-- The test ring. -/
def prod (p N h : ℕ) (b : Bool) : Product (A p N) := ofProduct (fun x y => act b ((p:R p N)^h*x.1) y)
  (fun x y z => by cases b <;> ext <;> simp [act] <;> ring)
  (fun x y z => act_add _ _ _ _)
  (fun x y z => by cases b <;> ext <;> simp [act] <;> ring)
lemma L (x y : A p N) : (prod p N h b).L x y = act b ((p:R p N)^h*x.1) y := rfl

lemma Lpow (x y : A p N) {k : ℕ} (hk : 0 < k) :
    ((prod p N h b).L x ^ k) y = act b ((p:R p N)^(h*k)*x.1^k) y := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl|h0
    · rw [zero_add,pow_one,L,mul_one,pow_one]
    · rw [pow_succ' ((prod p N h b).L x),Module.End.mul_apply,ih h0,L,compose]
      congr 1; ring

lemma zero_pow {k : ℕ} (hk : N ≤ k) : (p:R p N)^k = 0 :=
  pow_eq_zero_of_le hk (by exact_mod_cast ZMod.natCast_self (p^N))
lemma nonzero_pow (hp : p.Prime) {k : ℕ} (hk : k < N) : (p:R p N)^k ≠ 0 := by
  rw [← Nat.cast_pow,Ne,ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt (pow_pos hp.pos _) (Nat.pow_lt_pow_right hp.one_lt hk)

lemma exponent (x : A p N) : p^N • x = 0 := by
  have h (r : R p N) : p^N • r = 0 := by rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul]
  exact Prod.ext (h _) (h _)

lemma bounds (hh : 1 ≤ h) {m : ℕ} (hm : 2 ≤ m) : Bounds p m (prod p N h b).L := by
  refine Bounds.mono (by decide) ?_ hm
  have he (x y : A p N) : p • act b ((p:R p N)^(h-1)*x.1) y = (prod p N h b).L x y := by
    rw [scalar,L,← mul_assoc,← pow_succ',Nat.sub_add_cancel hh]
  rw [bounds_iff (by decide)]
  constructor
  · intro w x hw
    match w with
    | [a] => exact ⟨_,by rw [he a x]; simp⟩
    | [] | _::_::_ => simp at hw
  · intro w x hw hx
    match w with
    | [a,c] =>
      rw [word_cons,word_cons,word_nil,mul_one,Module.End.mul_apply,← he c,← act_smul,hx]
      cases b <;> ext <;> simp [act,L]
    | [] | [_] | _::_::_::_ => simp at hw

/-- The factorial law is a group law on every test ring. -/
theorem setup (hp : p.Prime) (h5 : 5 ≤ p) (hh : 1 ≤ h) (N : ℕ) (b : Bool) :
    Setup (prod p N h b) p 2 N where
  prime := hp
  pos := by decide
  two := by omega
  exponent := exponent
  bounds := bounds hh le_rfl
  room := .inl (by omega)

/-! ### The series -/

/-- The inverse of the prime-to-`p` part of `j!`. -/
def cf (p N j : ℕ) : R p N := ((j.factorial / p^val p j : ℕ) : R p N)⁻¹
lemma cf_mul (hp : p.Prime) (N j : ℕ) : ((j.factorial / p^val p j : ℕ) : R p N) * cf p N j = 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  refine ZMod.coe_mul_inv_eq_one _ (Nat.Coprime.pow_right N (Nat.Coprime.symm ?_))
  have hd : p^val p j ∣ j.factorial := pow_padicValNat_dvd
  rw [hp.coprime_iff_not_dvd,Nat.dvd_div_iff_mul_dvd hd,← pow_succ]
  exact pow_succ_padicValNat_not_dvd (Nat.factorial_ne_zero j)
lemma cf_one (p N : ℕ) : cf p N 1 = 1 := by simp [cf,val]

/-- The multiplier of the term of degree `i+1`. -/
def term (h : ℕ) (r : ℕ → ℕ) (x : R p N) (i : ℕ) : R p N :=
  cf p N (i+1) * p^(h*i-r (i+1)) * x^i
/-- The multiplier of the orbit series. -/
def g (h : ℕ) (r : ℕ → ℕ) (x : R p N) : R p N := ∑ i ∈ range (2*N+1), term h r x i
def G (h : ℕ) (r : ℕ → ℕ) (x : R p N) : R p N := x * g h r x
/-- The multiplier of `1 + V`. -/
def F (h : ℕ) (r : ℕ → ℕ) (x : R p N) : R p N := 1 + p^h * G h r x
def orbit (b : Bool) (h : ℕ) (r : ℕ → ℕ) (a : A p N) : A p N :=
  (if b then G h r a.1 else a.1, g h r a.1 * a.2)
def action (b : Bool) (h : ℕ) (t : ℕ → ℕ) (a x : A p N) : A p N := act b (F h t a.1 - 1) x

lemma half (hh : 1 ≤ h) {r : ℕ → ℕ} (hr : Fits r) (i : ℕ) : i ≤ 2*(h*i-r (i+1)) := by
  have h1 := hr (i+1) (Nat.succ_pos i)
  have h2 := Nat.le_mul_of_pos_left i hh
  omega
lemma term_zero (hr : Fits r) (x : R p N) : term h r x 0 = 1 := by
  have := hr 1 (by decide)
  simp [term,cf_one,show r 1 = 0 by omega]
lemma term_tail (hh : 1 ≤ h) {r : ℕ → ℕ} (hr : Fits r) (x : R p N) {i : ℕ} (hi : 2*N ≤ i) :
    term h r x i = 0 := by
  have := half hh hr i
  rw [term,zero_pow (by omega),mul_zero,zero_mul]

/-- The value of an admissible term. -/
lemma local_term (hp : p.Prime) (hh : 1 ≤ h) {r : ℕ → ℕ} {a x z : A p N} {i : ℕ}
    (hz : Allowed (prod p N h b) p 2 r a x (i+1) z) :
    z = if i = 0 then x else act b (term h r a.1 i) x := by
  obtain ⟨k,y,hk,hy,he⟩ := hz
  rw [Nat.add_sub_cancel] at hk he
  have cancel {u v : A p N}
      (e : ((i+1).factorial / p^val p (i+1)) • u = ((i+1).factorial / p^val p (i+1)) • v) : u = v := by
    have key (w : A p N) : (cf p N (i+1) * (((i+1).factorial / p^val p (i+1) : ℕ) : R p N)) • w = w := by
      rw [mul_comm,cf_mul hp,one_smul]
    rw [← key u,← key v,mul_smul,mul_smul,Nat.cast_smul_eq_nsmul,Nat.cast_smul_eq_nsmul,e]
  rcases Nat.eq_zero_or_pos i with rfl|hi
  · rw [if_pos rfl]
    obtain rfl : k = 0 := by omega
    have h0 : r (0+1) = 0 := by omega
    rw [h0,pow_zero,one_smul,pow_zero] at hy
    rw [hy] at he
    refine cancel (he.trans ?_)
    simp [val]
  · rw [if_neg hi.ne']
    refine cancel (he.trans ?_)
    have goal : ((prod p N h b).L a ^ (i-k)) y = act b ((p:R p N)^(h*i-r (i+1)) * a.1^i) x := by
      rcases Nat.eq_zero_or_pos (r (i+1)) with h0|h0
      · rw [h0,pow_zero,one_smul] at hy
        rw [hy,← Module.End.mul_apply,← pow_add,Nat.sub_add_cancel (by omega),Lpow a x hi,h0,Nat.sub_zero]
      · have hl : 0 < i-k := by omega
        have hn : r (i+1) ≤ h*(i-k) := by have := Nat.le_mul_of_pos_left (i-k) hh; omega
        have hc : ((prod p N h b).L a ^ (i-k)) y =
            act b ((p:R p N)^(h*(i-k)-r (i+1))*a.1^(i-k)) (p^r (i+1) • y) := by
          rw [Lpow a y hl,act_smul,scalar,Nat.cast_pow,← mul_assoc,← pow_add,Nat.add_sub_of_le hn]
        rw [hc,hy]
        rcases Nat.eq_zero_or_pos k with rfl|hk0
        · simp
        · rw [Lpow a x hk0,compose,mul_mul_mul_comm,← pow_add,← pow_add,Nat.sub_add_cancel (by omega),
            show h*(i-k)-r (i+1)+h*k = h*(i-k)+h*k-r (i+1) by omega,← Nat.mul_add,
            Nat.sub_add_cancel (by omega)]
    rw [goal,scalar,term,mul_assoc,← mul_assoc _ (cf p N (i+1)),cf_mul hp,one_mul]

lemma local_sum (hp : p.Prime) (hh : 1 ≤ h) {r : ℕ → ℕ} (hr : Fits r) {a x : A p N} {B : ℕ → A p N}
    (hB : ∀ j, 0 < j → Allowed (prod p N h b) p 2 r a x j (B j)) {k : ℕ} (hk : 2*N+1 ≤ k) :
    (∑ i ∈ range k, B (i+1)) = (if b then g h r a.1 * x.1 else x.1, g h r a.1 * x.2) := by
  have hb (i : ℕ) := local_term hp hh (hB (i+1) (Nat.succ_pos i))
  have hg : g h r a.1 = ∑ i ∈ range k, term h r a.1 i :=
    sum_subset (range_mono hk) fun i _ hi => term_tail hh hr _ (by simp at hi; omega)
  rw [hg]
  obtain ⟨k,rfl⟩ : ∃ l, k = l+1 := ⟨k-1,by omega⟩
  rw [sum_range_succ',sum_range_succ' (term h r a.1),hb 0,if_pos rfl,term_zero hr]
  simp only [hb,Nat.succ_ne_zero,if_false]
  cases b <;> ext <;> simp [act,Prod.fst_sum,Prod.snd_sum,add_mul,sum_mul]

/-- **The series on the test rings**, for arbitrary numbers of divisions. -/
theorem local_formulas (hp : p.Prime) (hh : 1 ≤ h) {r t : ℕ → ℕ} {W : A p N → A p N}
    {V : A p N → A p N → A p N} (hf : Flexible (prod p N h b) p 2 r t W V) :
    W = orbit b h r ∧ V = action b h t := by
  obtain ⟨hr,ht⟩ := hf.fits
  obtain ⟨B,C,hB,hC,i,hi⟩ := hf
  have e (a x : A p N) : W a = orbit b h r a ∧ V a x = action b h t a x := by
    obtain ⟨h1,h2⟩ := hi (max i (2*N+1)) (le_max_left _ _) a x
    rw [← h1,← h2,local_sum hp hh hr (hB a) (le_max_right _ _),
      local_sum hp hh ht (hC a x) (le_max_right _ _),L]
    cases b <;> constructor <;> ext <;> simp [act,orbit,action,F,G] <;> ring
  exact ⟨funext fun a => (e a a).1,funext fun a => funext fun x => (e a x).2⟩

/-! ### The orbit map -/

lemma unit_add (x : R p N) : IsUnit (1 + (p:R p N)*x) := by
  have hn : IsNilpotent ((p:R p N)*x) := ⟨N,by rw [mul_pow,zero_pow le_rfl,zero_mul]⟩
  exact hn.isUnit_one_add
lemma g_eq (hr : Fits r) (x : R p N) : g h r x = 1 + ∑ i ∈ range (2*N), term h r x (i+1) := by
  rw [g,sum_range_succ',term_zero hr,add_comm]
lemma g_unit (hh : 1 ≤ h) {r : ℕ → ℕ} (hr : Fits r) (x : R p N) : IsUnit (g h r x) := by
  have hd : (p:R p N) ∣ ∑ i ∈ range (2*N), term h r x (i+1) := dvd_sum fun i _ =>
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self _ (by have := half hh hr (i+1); omega)) _) _
  obtain ⟨u,hu⟩ := hd
  rw [g_eq hr,hu]; exact unit_add u
lemma G_slope (hh : 1 ≤ h) {r : ℕ → ℕ} (hr : Fits r) (x y : R p N) :
    ∃ u, IsUnit u ∧ G h r x - G h r y = (x-y)*u := by
  have he (z : R p N) : G h r z = z + ∑ i ∈ range (2*N),
      cf p N (i+2) * p^(h*(i+1)-r (i+2)) * z^(i+2) := by
    rw [G,g_eq hr,mul_add,mul_one,mul_sum]
    exact congrArg _ (sum_congr rfl fun i _ => by rw [term]; ring)
  have hd : (x-y)*p ∣ G h r x - G h r y - (x-y) := by
    rw [he,he,add_sub_add_comm,add_sub_cancel_left,← sum_sub_distrib]
    refine dvd_sum fun i _ => ?_
    rw [← mul_sub,mul_comm _ (x^(i+2)-y^(i+2))]
    exact mul_dvd_mul (sub_dvd_pow_sub_pow x y _) (dvd_mul_of_dvd_right
      (dvd_pow_self _ (by have hx := half hh hr (i+1); change i+1 ≤ 2*(h*(i+1)-r (i+2)) at hx; omega)) _)
  obtain ⟨u,hu⟩ := hd
  exact ⟨_,unit_add u,by rw [sub_eq_iff_eq_add.mp hu]; ring⟩

/-- Equality of one multiplier at two arguments implies equality of all the others. -/
lemma F_factor (hh : 1 ≤ h) {r t : ℕ → ℕ} (ht : Fits t) (hr : Fits r) {x y : R p N}
    (he : F h t x = F h t y) : F h r x = F h r y := by
  unfold F at *
  have hzero : (p:R p N)^h * (x-y) = 0 := by
    obtain ⟨u,hu,hg⟩ := G_slope hh ht x y
    apply hu.mul_right_cancel
    rw [zero_mul,mul_assoc,← hg,mul_sub,add_left_cancel he,sub_self]
  obtain ⟨u,_,hg⟩ := G_slope hh hr x y
  apply congrArg (1 + ·)
  rw [← sub_eq_zero,← mul_sub,hg,← mul_assoc,hzero,zero_mul]

theorem orbit_bij (hp : p.Prime) (hh : 1 ≤ h) {r : ℕ → ℕ} (hr : Fits r) (b : Bool) (N : ℕ) :
    Function.Bijective (orbit (p:=p) (N:=N) b h r) := by
  haveI : NeZero (p^N) := ⟨pow_ne_zero _ hp.ne_zero⟩
  suffices hinj : Function.Injective (orbit (p:=p) (N:=N) b h r) from
    ⟨hinj,Finite.injective_iff_surjective.mp hinj⟩
  intro a c he
  have hx : a.1 = c.1 := by
    have hf := congrArg Prod.fst he
    cases b
    · exact hf
    · change G h r a.1 = G h r c.1 at hf
      obtain ⟨u,hu,hg⟩ := G_slope hh hr a.1 c.1
      apply sub_eq_zero.mp
      apply hu.mul_right_cancel
      rw [zero_mul,← hg,hf,sub_self]
  refine Prod.ext hx ((g_unit hh hr c.1).mul_left_cancel ?_)
  have hs : g h r a.1 * a.2 = g h r c.1 * c.2 := congrArg Prod.snd he
  rwa [hx] at hs

/-- The law on the test rings. -/
lemma law_eq (Ω : A p N → A p N) (t : ℕ → ℕ) (x y : A p N) : law Ω (action b h t) x y =
    (if b then x.1 + F h t (Ω x).1 * y.1 else x.1 + y.1, x.2 + F h t (Ω x).1 * y.2) := by
  cases b <;> ext <;> simp [law,action,act] <;> ring

/-- The factorial multiplier is multiplicative, since the factorial law is associative. -/
theorem F_mul (hp : p.Prime) (h5 : 5 ≤ p) (hh : 1 ≤ h) (x y : R p N) :
    F h (val p) (x+y) = F h (val p) x * F h (val p) y := by
  let D := setup hp h5 hh N false
  have hf : Flexible (prod p N h false) p 2 (val p) (val p) D.W D.V := D.canonical.mpr ⟨rfl,rfl⟩
  obtain ⟨hW,hV⟩ := local_formulas hp hh hf
  have hΩ (z : A p N) : (D.Ω z).1 = z.1 := by
    have := congrArg Prod.fst (D.Ω_right z)
    rwa [hW] at this
  have h1 := congrArg Prod.snd (D.brace.assoc (x,0) (y,0) (0,1))
  have e (u v : A p N) : D.op u v = (u.1+v.1,u.2 + F h (val p) u.1 * v.2) := by
    rw [Setup.op,hV,law_eq,hΩ]; rfl
  rw [e,e,e,e] at h1
  simpa using h1

end
end Test
end Flow
