import Mathlib.Data.Nat.Sqrt

/-! Each test case is a pair of roots r < s. The certificate uses exact natural arithmetic and integer square roots. Advance the smaller term of the two recurrences at each comparison. -/
namespace D44.Cert

/-- No equality in the next n comparisons. -/
def sep (a b : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → Bool)
    (fun _ _ _ _ => true)
    (fun _ go x u y v =>
      bif Nat.ble y x then
        bif Nat.beq y x then false else go x u v (Nat.sub (Nat.mul b v) y)
      else go u (Nat.sub (Nat.mul a u) x) y v)
def compareBoth (u v c : ℕ) (n : ℕ) : Bool :=
  let A := 2+4*u*c
  let B := 2+4*v*c
  let i := Nat.sqrt (u*c+1)
  let j := Nat.sqrt (v*c+1)
  let x := 2*c*(u+i)+1
  let y := 2*c*(v+j)+1
  let m := 2*c*(i-u)-1
  let l := 2*c*(j-v)-1
  sep A B n x (A*x-1) y (B*y-1) && sep A B n m (A*m+1) l (B*l+1)

def fuel (c : ℕ) : ℕ := if 524288 ≤ c then 528 else 760

def test (r s : ℕ) : Bool :=
  let A := r*r-1
  let B := s*s-1
  let q := Nat.sqrt (A*(s*s))
  let u := Nat.sqrt (q*q-A*B)
  let a := A/u
  let b := B/u
  let t := q/u
  let c := u+a+b+2*u*a*b+2*r*s*t
  if 0<u ∧ u<a ∧ a<b ∧ u*a=A ∧ u*b=B ∧ a*b+1=t*t
  then compareBoth u a c (fuel c)
  else true

def below (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => f n && below f n

def line (s : ℕ) := below (fun r => test r s) s

end D44.Cert

namespace D44.Cert

theorem more (n : ℕ) (h : below line n = true) (e : line n = true) :
    below line (n+1) = true := by
  rw [below, e, h]
  rfl

theorem item {f : ℕ → Bool} {n r : ℕ} (h : below f n = true) (hr : r<n) : f r = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [below, Bool.and_eq_true] at h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hr) with lt|rfl
    · exact ih h.2 lt
    · exact h.1

end D44.Cert
