import Tripla
import Estacionamento

/-! Finite row computation using integer arithmetic. -/
namespace HLTV
namespace Triple

def fill {α : Type} (z : α) (step : ℕ → (ℕ → α) → α) : ℕ → ℕ → α
  | 0 => fun _ => z
  | r+1 =>
    let old := fill z step r
    fun i => if i == r then step r old else old i

def bin (k l : ℕ) : ℤ :=
  ((k.factorial / (l.factorial * (k-l).factorial) : ℕ) : ℤ)

/-- For positive m the rising factorial has constant term zero. -/
def positiveProduct (A m : ℕ) (x : Triple) : Triple :=
  let y := rising A m
  ⟨0, y.d*x.c, y.d*x.d + y.e*x.c⟩

def row (n : ℕ) (A : ℕ → ℕ) (k : ℕ) (rows : ℕ → ℕ → Triple) : ℕ → Triple :=
  if k == 0 then fun j => const j.factorial
  else
    fill (const 0) (fun j prev =>
      if j < k then neg (total (fun l => scale (bin k l) (rows l j)) k)
      else neg (total (fun l => scale (bin j l) (positiveProduct (A k) (j-l) (prev l))) j))
      (n+1)

def result (n : ℕ) (A : ℕ → ℕ) : Triple :=
  let table := fill (fun _ => const 0) (row n A) (n+1)
  total (fun k => scale (bin n k) (table k n)) (n+1)

def partials (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => partials a k + a k

def calculate (b : List ℕ) := result b.length (partials (profile b))

end Triple
end HLTV
