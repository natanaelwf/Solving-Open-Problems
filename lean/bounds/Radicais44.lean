import Dados44
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! Four square roots and the four fibers of degree twelve. -/
noncomputable section
namespace ATG44
open Erdos364
abbrev Signs := Bool × Bool
abbrev Labels := Fin 4 ⊕ Signs
abbrev Choices := Bool × Bool × Bool × Bool × (Signs → Fin 12)

variable {K L : Type} [Field K] [Field L] [CharZero K] {P : Params}

def signed (b : Bool) (x : K) : K := if b then x else -x
def combine (a b : Bool) := if a then b else !b

omit [CharZero K] in
lemma sq_signed (b : Bool) (x : K) : (signed b x)^2 = x^2 := by
  cases b <;> simp [signed]

omit [CharZero K] in
lemma signed_eq {x y : K} (h : x^2 = y^2) : ∃ b : Bool, x = signed b y := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with e|e
  · exact ⟨true,e⟩
  · exact ⟨false,e⟩

omit [CharZero K] in
lemma signed_signed (a b : Bool) (x : K) :
    signed a (signed b x) = signed (combine a b) x := by
  cases a <;> cases b <;> simp [signed,combine]

omit [CharZero K] in
lemma map_signed (f : K →+* L) (b : Bool) (x : K) :
    f (signed b x) = signed b (f x) := by cases b <;> simp [signed]

lemma denom_root {t : K} (ht : t^2 = P.G) : P.V t ≠ 0 := by
  apply left_ne_zero_of_mul
  rw [Params.pairV ht]
  exact pow_ne_zero _ (Nat.cast_ne_zero.mpr P.hD.ne')

structure Roots (P : Params) (K : Type) [Field K] where
  r : K
  i : K
  s : K
  t : K
  W : Signs → K
  hr : r^2 = 3
  hi : i^2 = -1
  hs : s^2 = P.B
  ht : t^2 = P.G
  hw : ∀ b, (W b)^12 * P.V (signed b.2 t) = P.A (signed b.1 s)

namespace Roots
variable (U : Roots P K)

lemma exists_roots (P : Params) (K : Type) [Field K] [CharZero K] [IsAlgClosed K] :
    Nonempty (Roots P K) := by
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (3:K) (n:=2) (by decide)
  obtain ⟨i,hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1:K) (n:=2) (by decide)
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq (P.B:K) (n:=2) (by decide)
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (P.G:K) (n:=2) (by decide)
  choose W hW using (fun b : Signs => IsAlgClosed.exists_pow_nat_eq
    (P.A (signed b.1 s)/P.V (signed b.2 t)) (n:=12) (by decide))
  refine ⟨⟨r,i,s,t,W,hr,hi,hs,ht,fun b => ?_⟩⟩
  exact (eq_div_iff (denom_root (P:=P) ((sq_signed _ t).trans ht))).mp (hW b)

def ζ := (U.r+U.i)/2

lemma hz : U.ζ^2-U.r*U.ζ+1=0 := by
  unfold ζ
  linear_combination (U.hi-U.hr)/4

def data : P.Data K :=
  ⟨U.s,U.t,U.r,U.ζ,U.W (true,true),U.hs,U.ht,U.hr,U.hz,U.hw (true,true)⟩

def val : Labels → K := Sum.elim ![U.r,U.i,U.s,U.t] U.W

def alt (a b : Bool) (j : Signs) : Signs := (combine j.1 a,combine j.2 b)

def images (c : Choices) : Labels → K :=
  let a := c.1
  let b := c.2.1
  let d := c.2.2.1
  let e := c.2.2.2.1
  let l := c.2.2.2.2
  Sum.elim ![signed a U.r,signed b U.i,signed d U.s,signed e U.t]
    (fun j => U.ζ^(l j).val * U.W (alt d e j))

lemma wn (j : Signs) : U.W j ≠ 0 := by
  have h : P.A (signed j.1 U.s) ≠ 0 := by
    apply left_ne_zero_of_mul
    rw [Params.pairA ((sq_signed _ _).trans U.hs)]
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr P.hD.ne')
  intro hj
  apply h
  rw [← U.hw j,hj]
  norm_num

lemma wing (f : K →+* K) {a b : Bool}
    (ha : f U.s = signed a U.s) (hb : f U.t = signed b U.t) (j : Signs) :
    ∃ l : Fin 12, f (U.W j) = U.ζ^l.val * U.W (alt a b j) := by
  have hm : f (U.W j)^12 * P.V (signed (alt a b j).2 U.t) =
      P.A (signed (alt a b j).1 U.s) := by
    simpa only [map_mul,map_pow,map_signed,Params.A,Params.V,map_add,map_neg,
      map_natCast,map_ofNat,ha,hb,signed_signed,alt] using congrArg f (U.hw j)
  have he := denom_root (P:=P) ((sq_signed (alt a b j).2 U.t).trans U.ht)
  have hh : f (U.W j)^12 = U.W (alt a b j)^12 :=
    mul_right_cancel₀ he (hm.trans (U.hw _).symm)
  have hh' : (f (U.W j) / U.W (alt a b j))^12 = 1 := by
    rw [div_pow,hh,div_self (pow_ne_zero _ (U.wn _))]
  obtain ⟨l,hl,ht⟩ := (Directions.primitive (by norm_num) (by norm_num) U.hr U.hz).eq_pow_of_pow_eq_one hh'
  exact ⟨⟨l,hl⟩,(div_eq_iff (U.wn _)).mp ht.symm⟩

lemma all_images (f : K →+* K) : ∃ c : Choices, ∀ l, f (U.val l) = U.images c l := by
  obtain ⟨a,ha⟩ := signed_eq (show (f U.r)^2 = U.r^2 by rw [← map_pow,U.hr,map_ofNat])
  obtain ⟨b,hb⟩ := signed_eq (show (f U.i)^2 = U.i^2 by rw [← map_pow,U.hi,map_neg,map_one])
  obtain ⟨d,hd⟩ := signed_eq (show (f U.s)^2 = U.s^2 by rw [← map_pow,U.hs,map_natCast])
  obtain ⟨e,he⟩ := signed_eq (show (f U.t)^2 = U.t^2 by rw [← map_pow,U.ht,map_natCast])
  choose k hk using U.wing f hd he
  refine ⟨(a,b,d,e,k),?_⟩
  rintro (j|j)
  · fin_cases j
    · exact ha
    · exact hb
    · exact hd
    · exact he
  · exact hk j

end Roots
end ATG44
