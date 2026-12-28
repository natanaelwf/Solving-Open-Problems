import Coords82

noncomputable section
namespace F82

def dup (A : K × K) : K × K :=
  let m := (3*A.1^2+2*D*A.1+B)/(2*A.2)
  let X := m^2-D-A.1-A.1
  (X,m*(A.1-X)-A.2)
def iter (x y : K) : ℕ → K × K
  | 0 => (x,y)
  | k+1 => dup (iter x y k)
def init (x y : K) := -(iter x y 4).1 / (iter x y 4).2 / 16

def four (a b c d : K) := a+b*alK+c*S+d*(alK*S)
def cp := four 854 200 360 704
def cq := four 370 954 156 140
def cr := four 385 461 290 468

def isInt (q : ℚ) := q.den%2 = 1
def isOK (z : K) := isInt (z.re.re-z.im.re) ∧ isInt (2*z.im.re) ∧
  isInt (z.re.im-z.im.im) ∧ isInt (2*z.im.im)
def valid (x y c : K) := y ≠ 0 ∧ (iter x y 1).2 ≠ 0 ∧ (iter x y 2).2 ≠ 0 ∧
  (iter x y 3).2 ≠ 0 ∧ (iter x y 4).2 ≠ 0 ∧ isOK ((init x y-c)/128)

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
theorem validP : valid xp yp cp := by unfold valid isOK isInt;decide +kernel
theorem validQ : valid xq yq cq := by unfold valid isOK isInt;decide +kernel
theorem validR : valid xr yr cr := by unfold valid isOK isInt;decide +kernel
end F82
