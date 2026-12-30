import Flow21123.Readings
import Flow21123.Lift

/-! # Arbitrary starting vectors and obstruction to lifts -/
namespace Flow
noncomputable section
variable {A : Type*} [AddCommGroup A] {P : Product A} {p m n j : ℕ}
namespace Defined
variable (D : Defined P p m n)
include D

lemma kill_power (a : A) {s i : ℕ} (hi : m*s ≤ i) (x : A) (hx : p^s • x = 0) :
    (P.L a ^ i) x = 0 := by
  have h := ((D.eval_X a).pow i).weaken (j:=m*s) (by simpa using hi)
  have h' := h.kills (0,x) (Prod.ext (by simp) hx)
  rw [pow_vec (D.Λ_vec a)] at h'
  exact congrArg Prod.snd h'

lemma unique {a x z z' : A} (hj : 0 < j)
    (h : Allowed P p m (val p) a x j z) (h' : Allowed P p m (val p) a x j z') : z = z' := by
  let l := j-1-m*val p j
  have aux (b : A) (hb : Allowed P p m (val p) a x j b) :
      ∃ y, p^val p j • y = (P.L a ^ l) x ∧
        (j.factorial / p^val p j) • b = (P.L a ^ (m*val p j)) y := by
    obtain ⟨i,y,hi,hy,hb⟩ := hb
    refine ⟨(P.L a ^ (l-i)) y,?_,?_⟩
    · rw [← map_nsmul,hy,← Module.End.mul_apply,← pow_add,Nat.sub_add_cancel (by unfold l; omega)]
    · rw [hb,← Module.End.mul_apply,← pow_add,show m*val p j+(l-i) = j-1-i by unfold l; omega]
  obtain ⟨y,hy,he⟩ := aux z h
  obtain ⟨w,hw,hf⟩ := aux z' h'
  have e := D.kill_power a (s:=val p j) le_rfl (y-w) (by rw [smul_sub,hy,hw,sub_self])
  rw [map_sub,sub_eq_zero,← he,← hf] at e
  obtain ⟨u,hu⟩ := units_exist D.prime n
  have h1 (b : A) : u j • (j.factorial / p^val p j) • b = b := by
    rw [smul_comm,D.unit_smul hu hj]
  exact (h1 z).symm.trans ((congrArg (fun t => u j • t) e).trans (h1 z'))

theorem all_terms (a x : A) (hj : 0 < j) :
    ∃ z, (∀ v, Allowed P p m (val p) a x j v ↔ v = z) ∧ (2*(m*n) < j → z = 0) := by
  obtain ⟨d,hd,_⟩ := compatible_exists D.exponent
  obtain ⟨u,hu⟩ := units_exist D.prime n
  have h := two_val D.toBase hj
  obtain ⟨i,y,hi,hy⟩ : ∃ i y, i ≤ m*val p j ∧ Calc (P.L a) d i (val p j) x y := by
    rcases Nat.eq_zero_or_pos (val p j) with h0|h0
    · exact ⟨0,x,Nat.zero_le _,by rw [h0]; exact .start x⟩
    · obtain ⟨y,hb⟩ := D.block d a x h0
      exact ⟨_,y,by omega,hb⟩
  have hv := D.term_allowed hd hu (j:=j) hj (a:=a) (x:=x) ⟨i,y,by omega,hy,rfl⟩
  refine ⟨_,fun v => ⟨fun h' => D.unique hj h' hv,fun he => he.symm ▸ hv⟩,fun ht => ?_⟩
  rw [D.kill_power a (s:=n) (by omega) y (D.exponent y),smul_zero]

end Defined

theorem Obstruction.no_lift {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (h1 : 2*k+5 ≤ p)
    (h2 : p ≤ 3*k+4) {B : Type*} [AddCommGroup B] (Q : Product B)
    (f : B →+ (Obstruction.M hp hk h1 h2).Ring) (hf : Function.Surjective f)
    (hm : ∀ a b, f (Q.L a b) = (Obstruction.P hp hk h1 h2).L (f a) (f b))
    (hr : ∀ (w : List B) x, w.length+1=k+2 → ∃ y, p • y = word Q.L w x)
    (hinj : ∀ x : B, p • x = 0 → x = 0) : False := by
  obtain ⟨Ω,_,hΩ,h⟩ := (Obstruction.defined hp hk h1 h2).lift_free f hf hm hinj hr
  exact Obstruction.not_associative hp hk h1 h2 hΩ h.assoc

/-- With one actual division and no multiplications left, commutation
can fail for a pullback fixing zero, even on two nonzero inputs. -/
theorem Mixed.move_failure (hp : p.Prime) (h11 : 11 ≤ p) :
    Property3 (Mixed.prod p) p ∧ (p-1)/4 * val p 1 = 0 ∧
    ∃ (d : Domain p (Mixed.B p) → Mixed.B p) (x y : Domain p (Mixed.B p)),
      Pullback p d ∧ (∀ t, t.1 = 0 → d t = 0) ∧ x.1 ≠ 0 ∧ y.1 ≠ 0 ∧
      (Mixed.prod p).L (0,1) x.1 = y.1 ∧ (Mixed.prod p).L (0,1) (d x) ≠ d y := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  refine ⟨(Mixed.defined (m:=(p-1)/4) hp (by omega) (by omega)).bounds,by simp [val],?_⟩
  have split (x : Domain p (Mixed.B p)) : ∃ c : Mixed.R p, p • ((1,c) : Mixed.B p) = x.1 := by
    obtain ⟨⟨a,c⟩,h⟩ := x.2
    refine ⟨c,?_⟩
    rw [← h,Mixed.smul_mk,Mixed.smul_mk,ZMod.natCast_self,zero_mul,zero_mul]
  choose e he using split
  let d : Domain p (Mixed.B p) → B p := fun x => if x.1 = 0 then 0 else (1,e x)
  have hd : Pullback p d := by
    intro x
    by_cases h : x.1 = 0
    · simp [d,h]
    · simp only [d,if_neg h]; exact he x
  let x : Domain p (Mixed.B p) := ⟨(0,p),(0,1),by rw [Mixed.smul_mk]; simp⟩
  let y : Domain p (Mixed.B p) := ⟨(0,(p:Mixed.R p)^2),(0,p),by rw [Mixed.smul_mk]; simp [pow_two]⟩
  have hx : x.1 ≠ 0 := fun h => Mixed.ne hp (show 1 < 2*p by omega)
    (by rw [pow_one]; exact congrArg Prod.snd h)
  have hy : y.1 ≠ 0 := fun h => Mixed.ne hp (show 2 < 2*p by omega) (congrArg Prod.snd h)
  refine ⟨d,x,y,hd,fun t h => by simp [d,h],hx,hy,?_,?_⟩
  · simp [Mixed.L,x,y,pow_two]
  · intro heq
    have he1 := congrArg Prod.fst heq
    simp [Mixed.L,d,hy] at he1

lemma Defined.fixed_zero (D : Defined P p m n) {a y : A} (h : y = P.L a y) : y = 0 := by
  have he (i : ℕ) : (P.L a ^ i) y = y := by
    induction i with
    | zero => rfl
    | succ i ih => rw [pow_succ',Module.End.mul_apply,ih,← h]
  exact (he (m*n)).symm.trans (D.kill_power a le_rfl y (D.exponent y))
end
end Flow
