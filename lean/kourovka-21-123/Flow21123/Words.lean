import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Division by powers of `p` on a torsion module

A `System` is a family of additive endomorphisms of a group `M` of exponent `p^n`
such that every product of `m` letters sends `M` into `pM` and kills `M[p]`.
For a word `w` with `2ms ≤ |w|` this gives a canonical endomorphism `S.divW w s`
which plays the role of `p^{-s} w`: cut the word, extract a `p^s`-th root of the value of
the right part and apply the left part.
-/

namespace Flow
noncomputable section

variable {ι : Type*}

/-- The length of a word. -/
abbrev len (w : FreeMonoid ι) := w.toList.length
@[simp] lemma len_one : len (1 : FreeMonoid ι) = 0 := rfl
@[simp] lemma len_mul (u v : FreeMonoid ι) : len (u*v) = len u + len v := by simp [len]
@[simp] lemma len_letter (a : ι) : len (FreeMonoid.of a) = 1 := rfl
@[simp] lemma len_ofList (l : List ι) : len (FreeMonoid.ofList l) = l.length := rfl

lemma cut (w : FreeMonoid ι) (k : ℕ) (h : k ≤ len w) :
    ∃ u v : FreeMonoid ι, w = u*v ∧ len u = k :=
  ⟨FreeMonoid.ofList (w.toList.take k), FreeMonoid.ofList (w.toList.drop k),
    (List.take_append_drop k w.toList).symm, (List.length_take.trans (min_eq_left h))⟩

abbrev EndZ (M : Type*) [AddCommGroup M] := Module.End ℤ M

/-- The two estimates needed of the alphabet. -/
structure System (ι : Type*) (M : Type*) [AddCommGroup M] (p m n : ℕ) where
  E : FreeMonoid ι →* EndZ M
  prime : p.Prime
  pos : 0 < m
  exponent : ∀ x : M, p^n • x = 0
  image : ∀ w, m ≤ len w → ∀ x : M, ∃ y : M, p • y = E w x
  kill : ∀ w, m ≤ len w → ∀ x : M, p • x = 0 → E w x = 0

namespace System
variable {M : Type*} [AddCommGroup M] {p m n : ℕ} (S : System ι M p m n)

lemma deep (w : FreeMonoid ι) (s : ℕ) (h : m*s ≤ len w) (x : M) :
    ∃ y : M, p^s • y = S.E w x := by
  induction s generalizing w with
  | zero => exact ⟨S.E w x, by simp⟩
  | succ s ih =>
    rw [Nat.mul_succ] at h
    obtain ⟨u,v,rfl,hu⟩ := cut w m (by omega)
    rw [len_mul] at h
    obtain ⟨y,hy⟩ := ih v (by omega)
    obtain ⟨z,hz⟩ := S.image u hu.ge y
    exact ⟨z, by rw [map_mul, Module.End.mul_apply, pow_succ, mul_smul, hz, ← map_nsmul, hy]⟩

lemma kills (w : FreeMonoid ι) (s : ℕ) (h : m*s ≤ len w) (x : M) (hx : p^s • x = 0) :
    S.E w x = 0 := by
  induction s generalizing w x with
  | zero => simp at hx; simp [hx]
  | succ s ih =>
    rw [Nat.mul_succ] at h
    obtain ⟨u,v,rfl,hu⟩ := cut w m (by omega)
    rw [len_mul] at h
    rw [map_mul, Module.End.mul_apply]
    apply S.kill u hu.ge
    rw [← map_nsmul]
    exact ih v (by omega) _ (by rw [← mul_smul, ← pow_succ]; exact hx)

lemma agree {w : FreeMonoid ι} {s : ℕ} (h : m*s ≤ len w) {x y : M}
    (he : p^s • x = p^s • y) : S.E w x = S.E w y := by
  rw [← sub_eq_zero, ← map_sub]
  exact S.kills _ s h _ (by rw [smul_sub, he, sub_self])

/-- A division with a specified cut is characterized without choosing roots. -/
def At (s : ℕ) (u v : FreeMonoid ι) (T : EndZ M) : Prop :=
  ∀ x y : M, p^s • y = S.E v x → T x = S.E u y

lemma existsAt {s : ℕ} {u v : FreeMonoid ι} (hu : m*s ≤ len u) (hv : m*s ≤ len v) :
    ∃ T, S.At s u v T := by
  choose t ht using S.deep v s hv
  let f : M →+ M := {
    toFun := fun x => S.E u (t x)
    map_zero' :=
      (S.agree hu (x:=t 0) (y:=0) (by rw [ht, smul_zero, map_zero])).trans (map_zero _)
    map_add' := by
      intro x y
      rw [← map_add]
      exact S.agree hu (by rw [ht, smul_add, ht, ht, map_add]) }
  exact ⟨f.toIntLinearMap, fun x y hy => S.agree hu ((ht x).trans hy.symm)⟩

def Good (w : FreeMonoid ι) (s : ℕ) (T : EndZ M) : Prop :=
  ∀ u v, w = u*v → m*s ≤ len u → m*s ≤ len v → S.At s u v T

lemma good_of_at {u v : FreeMonoid ι} {s : ℕ} {T : EndZ M}
    (hu : m*s ≤ len u) (hv : m*s ≤ len v) (ht : S.At s u v T) : S.Good (u*v) s T := by
  intro a b he ha hb x y hy
  by_cases h : len u ≤ len a
  · obtain ⟨a',c,ra,ha'⟩ := cut a (len u) h
    subst a
    rw [mul_assoc] at he
    obtain ⟨rfl,rfl⟩ : u = a' ∧ v = c*b := List.append_inj he ha'.symm
    rw [map_mul,Module.End.mul_apply]
    exact ht x _ (by rw [← map_nsmul,hy,map_mul,Module.End.mul_apply])
  · obtain ⟨u',c,ru,hu'⟩ := cut u (len a) (by omega)
    subst u
    rw [mul_assoc] at he
    obtain ⟨rfl,rfl⟩ : u' = a ∧ c*v = b := List.append_inj he hu'
    obtain ⟨z,hz⟩ := S.deep v s hv x
    rw [ht x z hz,map_mul,Module.End.mul_apply]
    exact S.agree ha (by rw [← map_nsmul,hz,hy,map_mul,Module.End.mul_apply])

lemma existsGood (w : FreeMonoid ι) (s : ℕ) (h : 2*(m*s) ≤ len w) : ∃ T, S.Good w s T := by
  obtain ⟨u,v,rfl,hu⟩ := cut w (m*s) (by omega)
  rw [len_mul] at h
  have hv : m*s ≤ len v := by omega
  obtain ⟨T,ht⟩ := S.existsAt hu.ge hv
  exact ⟨T,S.good_of_at hu.ge hv ht⟩

/-- The canonical value of `p^{-s} w`, for `2ms ≤ |w|`. -/
def divW (w : FreeMonoid ι) (s : ℕ) :=
  if h : 2*(m*s) ≤ len w then (S.existsGood w s h).choose else 0

lemma good {w : FreeMonoid ι} {s : ℕ} (h : 2*(m*s) ≤ len w) : S.Good w s (S.divW w s) := by
  rw [divW,dif_pos h]; exact (S.existsGood _ _ h).choose_spec

lemma atCut {u v : FreeMonoid ι} {s : ℕ} (hu : m*s ≤ len u) (hv : m*s ≤ len v)
    (x y : M) (h : p^s • y = S.E v x) : S.divW (u*v) s x = S.E u y :=
  S.good (by rw [len_mul]; omega) u v rfl hu hv x y h

lemma recover {w : FreeMonoid ι} {s : ℕ} (h : 2*(m*s) ≤ len w) (x : M) :
    p^s • (S.divW w s x) = S.E w x := by
  obtain ⟨u,v,rfl,hu⟩ := cut w (m*s) (by omega)
  rw [len_mul] at h
  have hv : m*s ≤ len v := by omega
  obtain ⟨y,hy⟩ := S.deep v s hv x
  rw [S.atCut hu.ge hv x y hy, ← map_nsmul,hy,map_mul,Module.End.mul_apply]

@[simp] lemma div_zero (w : FreeMonoid ι) : S.divW w 0 = S.E w := by
  ext x
  simpa using S.recover (w:=w) (s:=0) (by simp) x

lemma reduceD {w : FreeMonoid ι} {s t : ℕ} (h : 2*(m*s) ≤ len w) (ht : t ≤ s) :
    p^(s-t) • S.divW w s = S.divW w t := by
  obtain ⟨u,v,rfl,hu⟩ := cut w (m*s) (by omega)
  rw [len_mul] at h
  have he := Nat.mul_le_mul_left m ht
  have hv : m*s ≤ len v := by omega
  ext x
  obtain ⟨z,hz⟩ := S.deep v s hv x
  rw [LinearMap.smul_apply, S.atCut hu.ge hv x z hz, ← map_nsmul]
  exact (S.atCut (u:=u) (v:=v) (s:=t) (by omega) (by omega) x _ (by
    rw [← mul_smul, ← pow_add, Nat.add_sub_of_le ht, hz])).symm

lemma output {w : FreeMonoid ι} {s r : ℕ} (h : 2*(m*s) ≤ len w)
    (hr : m*r + m*s ≤ len w) (x : M) : ∃ y : M, p^r • y = S.divW w s x := by
  obtain ⟨u,v,rfl,hu⟩ := cut w (len w-m*s) (by omega)
  rw [len_mul] at h hr hu
  have hv : m*s ≤ len v := by omega
  obtain ⟨z,hz⟩ := S.deep v s hv x
  rw [S.atCut (u:=u) (by omega) hv x z hz]
  exact S.deep u r (by omega) _

/-- Division is multiplicative. -/
theorem product {u v : FreeMonoid ι} {s t : ℕ} (hu : 2*(m*s) ≤ len u) (hv : 2*(m*t) ≤ len v) :
    S.divW (u*v) (s+t) = S.divW u s * S.divW v t := by
  ext x
  rw [Module.End.mul_apply]
  rcases le_total t s with h|h
  · have hh := Nat.mul_le_mul_left m h
    obtain ⟨a,b,rfl,ha⟩ := cut u (m*(s+t)) (by rw [Nat.mul_add]; omega)
    rw [len_mul] at hu
    obtain ⟨y,hy⟩ := S.output hv (r:=t) (by omega) x
    have hb : m*(s-t) ≤ len b := by rw [Nat.mul_sub]; rw [Nat.mul_add] at ha; omega
    obtain ⟨z,hz⟩ := S.deep b _ hb y
    have he : p^(s+t) • z = S.E (b*v) x := by
      rw [map_mul, Module.End.mul_apply, ← S.recover hv x, ← hy,
        map_nsmul, map_nsmul, ← hz, ← mul_smul, ← mul_smul,
        ← pow_add, ← pow_add, show t+t+(s-t) = s+t by omega]
    rw [mul_assoc, S.atCut ha.ge
      (by rw [len_mul]; rw [Nat.mul_sub] at hb; rw [Nat.mul_add]; omega) x z he,
      ← hy, map_nsmul, ← LinearMap.smul_apply]
    have hk := S.reduceD (w:=a*b) (s:=s) (by rw [len_mul]; omega) (show s-t ≤ s by omega)
    rw [Nat.sub_sub_self h] at hk
    rw [hk,S.atCut (u:=a) (by rw [Nat.mul_sub]; rw [Nat.mul_add] at ha; omega) hb y z hz]
  · have hh := Nat.mul_le_mul_left m h
    obtain ⟨a,b,rfl,ha⟩ := cut v (m*t) (by omega)
    rw [len_mul] at hv
    have hb : m*t ≤ len b := by omega
    obtain ⟨y,hy⟩ := S.deep b t hb x
    obtain ⟨c,d,rfl,hc⟩ := cut a (m*t-m*s) (by omega)
    rw [len_mul] at ha
    have hd : m*s ≤ len d := by omega
    obtain ⟨z,hz⟩ := S.deep d s hd y
    have he : p^(s+t) • z = S.E (d*b) x := by
      rw [map_mul,Module.End.mul_apply, ← hy, map_nsmul, ← hz, ← mul_smul, ← pow_add, Nat.add_comm]
    rw [S.atCut (u:=c*d) (by rw [len_mul];omega) hb x y hy,map_mul,Module.End.mul_apply,
      ← hz, map_nsmul, map_nsmul, S.recover hu, mul_assoc c, ← mul_assoc u, S.atCut
        (u:=u*c) (v:=d*b) (s:=s+t) (by rw [len_mul,Nat.mul_add]; omega)
        (by rw [len_mul,Nat.mul_add]; omega) x z he,map_mul,Module.End.mul_apply]

/-- One-step form of the product rule, used when the right factor has room to spare. -/
lemma split {u v : FreeMonoid ι} {a b s : ℕ} (hu : 2*(m*a)+m*s ≤ len u)
    (hv : 2*(m*b)+m*s ≤ len v) (x : M) :
    ∃ y, p^s • y = S.divW v b x ∧ S.divW (u*v) (a+s+b) x = S.divW u a y := by
  obtain ⟨u₁,u₂,rfl,h₁⟩ := cut u (2*(m*a)) (by omega)
  obtain ⟨v₁,v₂,rfl,h₂⟩ := cut v (m*s) (by omega)
  rw [len_mul] at hu hv
  have hu₂ : m*s ≤ len u₂ := by omega
  have hv₂ : 2*(m*b) ≤ len v₂ := by omega
  have e₁ : S.divW (u₁*u₂) a = S.divW u₁ a * S.E u₂ := by
    simpa using S.product (u:=u₁) (v:=u₂) (s:=a) (t:=0) h₁.ge (by simp)
  have e₂ : S.divW (v₁*v₂) b = S.E v₁ * S.divW v₂ b := by
    simpa using S.product (u:=v₁) (v:=v₂) (s:=0) (t:=b) (by simp) hv₂
  have e₃ : S.divW (u₁*u₂*(v₁*v₂)) (a+s+b) = S.divW u₁ a * S.divW (u₂*v₁) s * S.divW v₂ b := by
    rw [show u₁*u₂*(v₁*v₂) = u₁*(u₂*v₁)*v₂ by simp only [mul_assoc],
      S.product (by simp only [len_mul]; rw [Nat.mul_add]; omega) hv₂,
      S.product h₁.ge (by rw [len_mul]; omega)]
  obtain ⟨y,hy⟩ := S.deep v₁ s h₂.ge (S.divW v₂ b x)
  refine ⟨y,by rw [hy,e₂]; rfl,?_⟩
  rw [e₃,e₁]
  simp only [Module.End.mul_apply]
  rw [S.atCut hu₂ h₂.ge _ y hy]

end System
end
end Flow
