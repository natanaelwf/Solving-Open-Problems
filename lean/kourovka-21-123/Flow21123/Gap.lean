import Flow21123.LogSeries
import Flow21123.Terms

/-!
# Logarithm after a change of translation

When the additive parts agree, a translation in their common fixed
space changes the affine logarithm by just that translation.
-/
namespace Flow
noncomputable section
open Finset
variable {A : Type*} [AddCommGroup A] {p m n : ℕ}

def translation (N : Base A p m n) {op : A → A → A} (B : IsBrace op) (a : A) :=
  (N.space.logV (aff N.exponent a (B.star a)) (pt A p n)).2

namespace Base
variable (N : Base A p m n)
include N
lemma same_tail {T : EndZ A} {x y z : A} (hxy : T x = T y) {j : ℕ} (hj : 2 ≤ j)
    (hz : AllowedLog T p m x j z) : AllowedLog T p m y j z := by
  obtain ⟨i,w,hi,hw,he⟩ := hz
  have h (v : A) (hv : T v = T y) (r : ℕ) (hr : 0 < r) : (T^r) v = (T^r) y := by
    obtain ⟨l,rfl⟩ : ∃ l, r = l+1 := ⟨r-1,by omega⟩
    rw [pow_succ,Module.End.mul_apply,Module.End.mul_apply,hv]
  cases i with
  | succ i => exact ⟨i+1,w,hi,hw.trans (h x hxy _ (by omega)),he⟩
  | zero =>
    have h2 := two_val' N (show 0 < j by omega)
    refine ⟨1,T w,by omega,?_,?_⟩
    · rw [pow_one,← hxy,← map_nsmul,hw,pow_zero,Module.End.one_apply]
    · rw [← Module.End.mul_apply,← pow_succ,show j-1-1+1 = j-1 by omega]
      simpa only [Nat.sub_zero] using he

lemma log_delta {U V : EndZ (Space A p n)} {T : EndZ A} {x y : A}
    (su : Small p m U) (sv : Small p m V)
    (hu : ∀ a, U (0,a) = (0,T a)) (hv : ∀ a, V (0,a) = (0,T a))
    (u : U (pt A p n) = (0,x)) (v : V (pt A p n) = (0,y)) (h : T x = T y) :
    (N.space.logV U (pt A p n)).2 - (N.space.logV V (pt A p n)).2 = x-y := by
  choose z hz using fun j => log_term N.space su hu u (Nat.succ_pos (j+1))
  let terms (a : A) (j : ℕ) := if j = 1 then a else z (j-2)
  have ex (a : A) (ha : T x = T a) (j : ℕ) (hj : 0 < j) :
      AllowedLog T p m a j (terms a j) := by
    by_cases e : j = 1
    · subst j
      exact ⟨0,a,by simp,by simp,by simp [terms]⟩
    obtain ⟨l,rfl⟩ : ∃ l, j = l+2 := ⟨j-2,by omega⟩
    simpa [terms] using N.same_tail ha (by omega : 2 ≤ l+2) (hz l)
  rw [← log_sum N.space su hu u (ex x rfl) (N:=2*(m*n)+1) (by omega),
    ← log_sum N.space sv hv v (ex y h) (N:=2*(m*n)+1) (by omega),
    sum_range_succ',sum_range_succ']
  simp [terms]

end Base

namespace Defined
variable {P : Product A} (D : Defined P p m n)

lemma orbit_gap {a z : A} (hp : Allowed P p m (val p) a a p z)
    (ht : ∀ i, p ≤ i → Allowed P p m (val p) a a (i+1) 0) :
    D.W a - (D.shortH a (pt A p n)).2 = z := by
  have B := D.base
  have hs := D.small a
  have hX := B.eval_X (D.Λ a) hs
  choose Y hY using fun i : ℕ => (B.sys1 (D.Λ a) hs).exists_eval B.two
    ((Adm.X (p:=p) ()).expTerm B.prime (Nat.succ_pos i))
  have e : B.plusV (D.Λ a) = ∑ i ∈ range (2*(m*n)+p), Y i :=
    (B.eval_plus_of (by omega) hX).unique (System.Eval.sum fun i _ => hY i)
  have ev (i : ℕ) {b : A} (hb : Allowed P p m (val p) a a (i+1) b) :
      Y i (pt A p n) = (0,b) := by
    obtain ⟨k,y,h3,h4,h5⟩ := hb
    exact term_vec B hs (D.Λ_vec a) (Nat.factorial_pos _) (Nat.succ_pos i)
      ((two_val B (Nat.succ_pos i)).trans (by omega)) (hY i) (D.Λ_pt a) h3 h4 h5
  have cut' : B.plusV (D.Λ a) (pt A p n) = ∑ i ∈ range p, Y i (pt A p n) := by
    rw [e,LinearMap.sum_apply]
    symm
    refine sum_subset (range_mono (by omega)) fun i _ h => ?_
    exact ev i (ht i (by rw [mem_range] at h; omega))
  have e' : Short.plus p n (D.Λ a) = ∑ i ∈ range (p-1), Y i :=
    (Short.ev_plus hX).unique (System.Eval.sum fun i _ => hY i)
  have hl := ev (p-1) (b:=z) (by rw [Nat.sub_add_cancel D.prime.pos]; exact hp)
  have sum : (∑ i ∈ range p, Y i (pt A p n)) =
      (∑ i ∈ range (p-1), Y i (pt A p n)) + (0,z) := by
    have := sum_range_succ (fun i => Y i (pt A p n)) (p-1)
    rwa [Nat.sub_add_cancel D.prime.pos,hl] at this
  rw [W,H,Base.Exp,shortH,Short.exp,LinearMap.add_apply,LinearMap.add_apply,
    cut',sum,e',LinearMap.sum_apply]
  simp only [Prod.snd_add]
  abel

lemma log_short_pt {a : A} (h : D.Stops) (hv : ∀ b, D.shortH a (0,b) = D.H a (0,b))
    (ht : P.L a (D.W a - (D.shortOrbit h).W a) = 0) :
    (D.base.logV (D.shortH a - 1) (pt A p n)).2 = a - (D.W a - (D.shortOrbit h).W a) := by
  let U := D.H a - 1
  let V := D.shortH a - 1
  let T : EndZ A := ((LinearMap.snd ℤ (ZMod (p^n)) A).comp U).comp (LinearMap.inr ℤ _ _)
  have hu (b : A) : U (0,b) = (0,T b) := by
    refine Prod.ext ?_ rfl
    simp [U,H_vec]
  have hv' (b : A) : V (0,b) = (0,T b) := by
    rw [← hu]; simp only [V,U,LinearMap.sub_apply,hv]
  have hu0 : U (pt A p n) = (0,D.W a) := by rw [show U = D.H a - 1 from rfl,LinearMap.sub_apply,H_pt,Module.End.one_apply]; simp [pt]
  have hv0 : V (pt A p n) = (0,(D.shortOrbit h).W a) := by
    change (D.shortOrbit h).H a (pt A p n) - pt A p n = _
    rw [Orbit.base]; simp [pt]
  have hs : Small p m U := by
    rw [show U = D.base.plusV (D.Λ a) from add_sub_cancel_left _ _]
    exact Base.small_of_eval (D.base.eval_plus (D.eval_X a))
  have hs' : Small p m V := by
    rw [show V = Short.plus p n (D.Λ a) from add_sub_cancel_left _ _]
    exact Base.small_of_eval (Short.ev_plus (D.eval_X a))
  have he : T (D.W a) = T ((D.shortOrbit h).W a) := by
    rw [← sub_eq_zero,← map_sub]
    apply_fun (fun b => ((0,b) : Space A p n)) using (by intro b c h; exact congrArg Prod.snd h)
    dsimp only
    rw [← hu]
    change D.H a _ - _ = 0
    rw [sub_eq_zero,Module.End.one_apply,D.fixed,Λ_vec,ht]
    rfl
  have hh := D.toBase.log_delta hs hs' hu hv' hu0 hv0 he
  rw [show U = D.base.Exp (D.Λ a) - 1 from rfl,D.base.log_Exp (D.small a),Λ_pt] at hh
  rw [← hh,sub_sub_cancel]
end Defined
end
end Flow
