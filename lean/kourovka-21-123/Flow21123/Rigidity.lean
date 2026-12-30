import Flow21123.TestRings

/-!
# Associativity forces the factorial number of divisions

The numbers of divisions `r j` in the orbit series and `t j` in the action series are arbitrary.
If the operation satisfies one instance of the power identity on the test rings, then
`r j = t j = v_p(j!)` for all `j ≥ 1`.
-/

namespace Flow

/-- One instance of the power identity `x^{∘k} ∘ y = x ∘ (⋯ (x ∘ y))`. Both iterations make sense
for an operation which is not associative. -/
def PowerAt {A : Type*} [Zero A] (k : ℕ) (op : A → A → A) (x y : A) :=
  op ((op x)^[k] 0) y = (op x)^[k] y

lemma IsBrace.power_at {A : Type*} [AddCommGroup A] {op : A → A → A}
    (B : IsBrace op) (k : ℕ) (x y : A) : PowerAt k op x y := by
  unfold PowerAt
  induction k with
  | zero => exact B.idL _
  | succ k ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',B.assoc,ih]
lemma power_of_assoc {A : Type*} [Zero A] {op : A → A → A}
    (ha : ∀ a b c, op (op a b) c = op a (op b c)) (he : ∀ x, op x 0 = x) {k : ℕ} (hk : 0 < k)
    (x y : A) : PowerAt k op x y := by
  obtain ⟨k,rfl⟩ : ∃ l, k = l+1 := ⟨k-1,by omega⟩
  clear hk
  unfold PowerAt
  induction k with
  | zero => simp [he]
  | succ k ih => rw [Function.iterate_succ_apply',ha,ih,Function.iterate_succ_apply' (op x) (k+1) y]

/-- The test: one pair of elements and the exponent `p` on each ring of rank two. -/
def PrimeTest (p m : ℕ) (r t : ℕ → ℕ) : Prop :=
  ∀ (h N : ℕ), 2 ≤ h → 1 ≤ N → ∀ b : Bool,
    ∃ W V Ω, Flexible (Test.prod p N h b) p m r t W V ∧ Function.RightInverse Ω W ∧
       PowerAt p (law Ω V) (W (1,0)) (0,1)

namespace Test
noncomputable section
open Finset
variable {p N h d : ℕ} {r t : ℕ → ℕ}

/-! ### Separation of two counts by a modulus -/

/-- The coefficient of `x^j` in the multiplier. -/
def coef (p N h : ℕ) (r : ℕ → ℕ) (j : ℕ) : R p N := cf p N j * p^(h*j-r j)

lemma expansion (hh : 1 ≤ h) (hr : Fits r) (x : R p N) :
    F h r x = 1 + ∑ i ∈ range (2*N+1), coef p N h r (i+1) * x^(i+1) := by
  rw [F,G,g,mul_sum,mul_sum]
  refine congrArg _ (sum_congr rfl fun i _ => ?_)
  have h1 := hr (i+1) (Nat.succ_pos i)
  have h2 := Nat.le_mul_of_pos_left i hh
  have he : h*(i+1)-r (i+1) = h + (h*i-r (i+1)) := by rw [Nat.mul_succ]; omega
  rw [term,coef,he,pow_add]; ring

lemma leading (hp : p.Prime) (hN : N = h*d-r d+2) : (p:R p N) * coef p N h r d ≠ 0 := by
  have hu : IsUnit (cf p N d) := isUnit_of_mul_eq_one _ _ (by rw [mul_comm]; exact cf_mul hp N d)
  rw [coef,mul_left_comm,← pow_succ']
  intro hz
  exact nonzero_pow (N:=N) (k:=h*d-r d+1) hp (by omega) (hu.mul_left_cancel (by rw [hz,mul_zero]))

lemma isolate (hp : p.Prime) (hr : r d ≤ d-1) (ht : t d ≤ d-1) (hne : r d ≠ t d)
    (hd : 2 ≤ d) (hh : h = d+3) (hN : N = h*d-max (r d) (t d)+2) :
    (p:R p N)^2 * (coef p N h r d - coef p N h t d) = 0 ∧
    (p:R p N) * (coef p N h r d - coef p N h t d) ≠ 0 := by
  have hlow : d ≤ h*d := Nat.le_mul_of_pos_left _ (by omega)
  have hz (s : ℕ → ℕ) (k : ℕ) (hk : N ≤ k+(h*d-s d)) : (p:R p N)^k * coef p N h s d = 0 := by
    rw [coef,mul_left_comm,← pow_add,zero_pow hk,mul_zero]
  constructor
  · rw [mul_sub,hz r 2 (by omega),hz t 2 (by omega),sub_self]
  rw [mul_sub]
  rcases lt_or_gt_of_ne hne with h|h
  · have he := hz r 1 (by omega)
    rw [pow_one] at he
    rw [he,zero_sub,neg_ne_zero]
    exact leading hp (by omega)
  · have he := hz t 1 (by omega)
    rw [pow_one] at he
    rw [he,sub_zero]
    exact leading hp (by omega)

lemma after (hr : Fits r) (hh : h = d+3) (hN : N ≤ h*d+2) {j : ℕ} (hj : d < j) : coef p N h r j = 0 := by
  have hl := Nat.mul_le_mul_left (h-1) (show d+1 ≤ j by omega)
  rw [Nat.sub_mul,Nat.sub_mul,one_mul,one_mul,Nat.mul_succ] at hl
  have := hr j (by omega)
  rw [coef,zero_pow (show N ≤ h*j-r j by omega),mul_zero]

/-- At a suitable modulus two multipliers differ by a single monomial which is not additive. -/
lemma separation (hp : p.Prime) (hr : Fits r) (ht : Fits t) (hd : 2 ≤ d) (hne : r d ≠ t d)
    (hprev : ∀ j, 0 < j → j < d → r j = t j) (hh : h = d+3) (hN : N = h*d-max (r d) (t d)+2) :
    ∃ C : R p N, (p:R p N)^2*C = 0 ∧ (p:R p N)*C ≠ 0 ∧ ∀ x : R p N, F h r x - F h t x = C*x^d := by
  have h1 := hr d (by omega)
  have h2 := ht d (by omega)
  have hl' := Nat.mul_le_mul_right d (show 2 ≤ h by omega)
  obtain ⟨hz,hn⟩ := isolate hp (by omega : r d ≤ d-1) (by omega : t d ≤ d-1) hne hd hh hN
  refine ⟨_,hz,hn,fun x => ?_⟩
  rw [expansion (by omega) hr,expansion (by omega) ht,add_sub_add_left_eq_sub,
    ← sum_sub_distrib,sum_eq_single_of_mem (d-1) (mem_range.mpr (by omega)) (fun i _ hi => by
      by_cases h : i+1 < d
      · rw [coef,coef,hprev _ (by omega) h,sub_self]
      · rw [after hr hh (by omega) (by omega),after ht hh (by omega) (by omega),sub_self]),
    Nat.sub_add_cancel (by omega),sub_mul]

/-! ### The recursion given by the test -/

/-- A sequence `S 0 = 1`, `S (k+1) = F_r(1) + F_t(1) (S k - 1)` with `S p = F_r(p)`. -/
def Recurs (p N h : ℕ) (r t : ℕ → ℕ) : Prop :=
  ∃ S : ℕ → R p N, S 0 = 1 ∧ (∀ k, S (k+1) = F h r 1 + F h t 1 * (S k - 1)) ∧ S p = F h r (p:R p N)

lemma F_nat (hp : p.Prime) (h5 : 5 ≤ p) (hh : 1 ≤ h) (n : ℕ) :
    F h (val p) (n:R p N) = (F h (val p) (1:R p N))^n := by
  induction n with
  | zero => simp [F,G]
  | succ n ih => rw [Nat.cast_succ,F_mul hp h5 hh,ih,pow_succ]

/-- The iterates of the left translation by `W(1,0)`. -/
lemma iterate_test (hp : p.Prime) (hh : 1 ≤ h) (hr : Fits r) {b : Bool} {Ω : A p N → A p N}
    (hi : Function.RightInverse Ω (orbit b h r))
    (ha : PowerAt p (law Ω (action b h t)) (orbit b h r (1,0)) (0,1)) :
    ∃ (q : ℕ → R p N) (z : R p N), q 0 = 0 ∧
      (∀ k, q (k+1) = if b then G h r 1 + F h t 1 * q k else 1 + q k) ∧
      (if b then G h r z else z) = q p ∧ F h t z = (F h t (1:R p N))^p := by
  let op := law Ω (action b h t)
  let X := orbit (p:=p) (N:=N) b h r (1,0)
  have hx : Ω X = (1,0) := (orbit_bij hp hh hr b N).1 (hi _)
  have e (x y : A p N) : op x y = _ := law_eq Ω t x y
  have hz : X.2 = 0 := by simp [X,orbit]
  have hf : X.1 = if b then G h r 1 else 1 := rfl
  have snd (k : ℕ) (y : A p N) : ((op X)^[k] y).2 = (F h t 1)^k*y.2 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply',e]
      simp only [hz,hx,zero_add,ih,pow_succ',mul_assoc]
  refine ⟨fun k => ((op X)^[k] 0).1,(Ω ((op X)^[p] 0)).1,rfl,fun k => ?_,?_,?_⟩
  · dsimp only
    rw [Function.iterate_succ_apply',e,hx,hf]
    cases b <;> rfl
  · exact congrArg Prod.fst (hi _)
  · have he : op ((op X)^[p] 0) (0,1) = (op X)^[p] (0,1) := ha
    rw [e] at he
    simpa only [snd,Prod.snd_zero,mul_zero,zero_add,mul_one] using congrArg Prod.snd he

lemma realize (hp : p.Prime) {m : ℕ} (hm : 2 ≤ m) (hh : 2 ≤ h) (hN : 1 ≤ N) (hw : PrimeTest p m r t)
    (b : Bool) : ∃ Ω : A p N → A p N, Function.RightInverse Ω (orbit b h r) ∧
      PowerAt p (law Ω (action b h t)) (orbit b h r (1,0)) (0,1) := by
  obtain ⟨W,V,Ω,hf,hi,ha⟩ := hw h N hh hN b
  obtain ⟨rfl,rfl⟩ := local_formulas hp (by omega) (hf.weaken hm)
  exact ⟨Ω,hi,ha⟩

lemma action_recurs (hp : p.Prime) {m : ℕ} (hm : 2 ≤ m) (hh : 2 ≤ h) (hN : 1 ≤ N)
    (hr : Fits r) (hw : PrimeTest p m r t) : Recurs p N h t t := by
  obtain ⟨Ω,hi,ha⟩ := realize hp hm hh hN hw false
  obtain ⟨q,z,hq,hk,hz,hf⟩ := iterate_test hp (by omega) hr hi ha
  have eq (k : ℕ) : q k = k := by
    induction k with
    | zero => rw [hq,Nat.cast_zero]
    | succ k ih => rw [hk,ih,Nat.cast_succ]; simp [add_comm]
  change z = q p at hz
  rw [hz,eq] at hf
  refine ⟨fun k => (F h t (1:R p N))^k,pow_zero _,fun k => ?_,hf.symm⟩
  dsimp only
  rw [pow_succ']; ring

lemma orbit_recurs (hp : p.Prime) (h5 : 5 ≤ p) {m : ℕ} (hm : 2 ≤ m) (hh : 2 ≤ h) (hN : 1 ≤ N)
    (hr : Fits r) (hs : Fits (val p)) (hw : PrimeTest p m r (val p)) : Recurs p N h r (val p) := by
  obtain ⟨Ω,hi,ha⟩ := realize hp hm hh hN hw true
  obtain ⟨q,z,hq,hk,hz,hf⟩ := iterate_test hp (by omega) hr hi ha
  change G h r z = q p at hz
  rw [← F_nat hp h5 (by omega) p] at hf
  have he := F_factor (by omega) hs hr hf
  refine ⟨fun k => 1+(p:R p N)^h*q k,by simp [hq],fun k => ?_,?_⟩
  · dsimp only
    rw [hk,if_pos rfl]
    unfold F
    ring
  · rw [← he,F,hz]

/-- At the separating modulus the first discrepancy is added once in every step of the
recursion. The value at `p` does not contain it. -/
lemma recurs_impossible (hp : p.Prime) (h5 : 5 ≤ p) (hr : Fits r) (hs : Fits (val p))
    (hd : 2 ≤ d) (hne : r d ≠ val p d) (hprev : ∀ j, 0 < j → j < d → r j = val p j)
    (hh : h = d+3) (hN : N = h*d-max (r d) (val p d)+2)
    (ht : t = r ∨ t = val p) (ha : Recurs p N h r t) : False := by
  obtain ⟨C,hz,hn,hc⟩ := separation hp hr hs hd hne hprev hh hN
  obtain ⟨S,h0,hk,hp'⟩ := ha
  have h1 : F h r (1:R p N) - F h (val p) 1 = C := by simpa using hc 1
  have hmul (u : ℕ → ℕ) (x : R p N) : (F h u x - 1)*C = 0 := by
    have hu : (p:R p N)^h*C = 0 := by
      rw [← Nat.sub_add_cancel (by omega : 2 ≤ h),pow_add,mul_assoc,hz,mul_zero]
    rw [F,add_sub_cancel_left,mul_right_comm,hu,zero_mul]
  have ht' (x : R p N) : (F h t 1 - F h (val p) (1:R p N)) * (F h (val p) x - 1) = 0 := by
    rcases ht with rfl | rfl
    · rw [h1,mul_comm,hmul]
    · rw [sub_self,zero_mul]
  have eq (k : ℕ) : S k - F h (val p) (k:R p N) = (k:R p N)*C := by
    induction k with
    | zero => simp [h0,F,G]
    | succ k ih =>
      rw [hk,Nat.cast_succ,add_comm (k:R p N),F_mul hp h5 (by omega)]
      linear_combination h1 + F h t (1:R p N) * ih + (k:R p N) * hmul t 1 + ht' k
  apply hn
  rw [← eq p,hp',hc,mul_comm,← Nat.sub_add_cancel hd,pow_add,mul_assoc,hz,mul_zero]

lemma force (hp : p.Prime) (h5 : 5 ≤ p) (hr : Fits r) (hs : Fits (val p))
    (ht : t = r ∨ t = val p) (he : ∀ h N : ℕ, 2 ≤ h → 1 ≤ N → Recurs p N h r t) :
    ∀ j, 0 < j → r j = val p j := by
  classical
  by_contra! hbad
  let d := Nat.find hbad
  obtain ⟨hd,hne⟩ := Nat.find_spec hbad
  have hprev (j) (hj : 0 < j) (hlt : j < d) : r j = val p j := by
    by_contra h
    exact Nat.find_min hbad hlt ⟨hj,h⟩
  have h2 : 2 ≤ d := by
    have h1 := hr _ hd
    have h2' := hs _ hd
    unfold d; omega
  exact recurs_impossible hp h5 hr hs h2 hne hprev rfl rfl ht
    (he (d+3) ((d+3)*d-max (r d) (val p d)+2) (by omega) (by omega))

end
end Test

/-- **Rigidity.** One instance of the power identity on each test ring forces the factorial number
of divisions in both series. -/
theorem prime_rigidity {p m : ℕ} {r t : ℕ → ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (hm : 2 ≤ m)
    (hw : PrimeTest p m r t) : ∀ j, 0 < j → r j = val p j ∧ t j = val p j := by
  have hs : Fits (val p) := by
    intro j hj
    have := two_val (Test.setup hp h5 le_rfl 1 false).toBase hj
    omega
  obtain ⟨_,_,_,hf,_⟩ := hw 2 1 le_rfl le_rfl false
  obtain ⟨hr,ht⟩ := (hf.weaken hm).fits
  have ha := Test.force (t:=t) hp h5 ht hs (Or.inl rfl)
    (fun _ _ hh hN => Test.action_recurs hp hm hh hN hr hw)
  have hw' : PrimeTest p m r (val p) := by
    intro h N hh hN b
    obtain ⟨W,V,Ω,hf,hi,he⟩ := hw h N hh hN b
    exact ⟨_,_,_,hf.congr (fun _ _ => rfl) ha,hi,he⟩
  have hb := Test.force (t:=val p) hp h5 hr hs (Or.inr rfl)
    (fun _ _ hh hN => Test.orbit_recurs hp h5 hm hh hN hr hs hw')
  exact fun j hj => ⟨hb j hj,ha j hj⟩

/-- Associativity on the test rings implies the power identity. -/
theorem prime_of_assoc {p m : ℕ} {r t : ℕ → ℕ} (hp : p.Prime) (hm : 2 ≤ m)
    (h : ∀ (h N : ℕ), 2 ≤ h → 1 ≤ N → ∀ b : Bool, ∃ W V Ω,
      Flexible (Test.prod p N h b) p m r t W V ∧ Function.RightInverse Ω W ∧
      ∀ x y z, law Ω V (law Ω V x y) z = law Ω V x (law Ω V y z)) : PrimeTest p m r t := by
  intro h' N hh hN b
  obtain ⟨W,V,Ω,hf,hi,ha⟩ := h h' N hh hN b
  obtain ⟨_,hV⟩ := Test.local_formulas hp (by omega) (hf.weaken hm)
  have he (a : Test.A p N) : law Ω V a 0 = a := by
    rw [hV,Test.law_eq]; cases b <;> simp
  exact ⟨W,V,Ω,hf,hi,power_of_assoc ha he hp.pos _ _⟩

end Flow
