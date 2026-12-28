import Recorrencia
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff

/-! Computation modulo X³, justified on the first three coordinates. -/
namespace HLTV
open Finset Polynomial

@[ext] structure Triple where
  c : ℤ
  d : ℤ
  e : ℤ
  deriving DecidableEq, Repr, Inhabited

namespace Triple

def const (c : ℤ) : Triple := ⟨c,0,0⟩
def plus (a b : Triple) : Triple := ⟨a.c+b.c,a.d+b.d,a.e+b.e⟩
def neg (a : Triple) : Triple := ⟨-a.c,-a.d,-a.e⟩
def scale (k : ℤ) (a : Triple) : Triple := ⟨k*a.c,k*a.d,k*a.e⟩
def times (a b : Triple) : Triple :=
  ⟨a.c*b.c,a.c*b.d+a.d*b.c,a.c*b.e+a.d*b.d+a.e*b.c⟩
def total (f : ℕ → Triple) : ℕ → Triple
  | 0 => const 0
  | n+1 => plus (total f n) (f n)

def rising (A : ℕ) : ℕ → Triple
  | 0 => const 1
  | n+1 => times ⟨n,A,0⟩ (rising A n)

noncomputable def trunc (P : ℤ[X]) : Triple := ⟨P.coeff 0,P.coeff 1,P.coeff 2⟩

lemma trunc_add (P Q : ℤ[X]) : trunc (P+Q) = plus (trunc P) (trunc Q) := by
  simp [trunc,plus]

lemma trunc_neg (P : ℤ[X]) : trunc (-P) = neg (trunc P) := by
  simp [trunc,neg]

lemma trunc_C (k : ℤ) : trunc (C k) = const k := by
  simp only [trunc,const,coeff_C];simp

lemma trunc_scale (k : ℤ) (P : ℤ[X]) : trunc (C k * P) = scale k (trunc P) := by
  simp [trunc,scale]

lemma trunc_times (P Q : ℤ[X]) : trunc (P*Q) = times (trunc P) (trunc Q) := by
  simp [trunc,times,coeff_mul,Finset.Nat.antidiagonal_succ,add_assoc]

lemma trunc_sum (f : ℕ → ℤ[X]) (n : ℕ) :
    trunc (∑ i ∈ range n, f i) = total (fun i => trunc (f i)) n := by
  induction n with
  | zero => simp [total,trunc,const]
  | succ n ih => rw [sum_range_succ,trunc_add,ih,total]

lemma total_congr {f g : ℕ → Triple} {n : ℕ} (h : ∀ i < n, f i = g i) :
    total f n = total g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [total];rw [ih (fun i hi => h i (by omega)),h n (by omega)]

lemma trunc_rise (A m : ℕ) : trunc (rise A m) = rising A m := by
  induction m with
  | zero => rw [rise,←C_1,trunc_C,rising]
  | succ m ih =>
    rw [rise,trunc_times,ih,rising,trunc_add,trunc_C,trunc_scale]
    simp [trunc,plus,scale,const,coeff_X]

end Triple
end HLTV
