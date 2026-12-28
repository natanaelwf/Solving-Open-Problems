import At41

/-! Finite certificate over the two ramified extensions of ℚ₂. -/
noncomputable section
namespace F82
abbrev R16 := Ext (2:ZMod 16)

def squares16 : List R16 :=
  [⟨0,0⟩,⟨1,0⟩,⟨1,4⟩,⟨1,8⟩,⟨1,12⟩,⟨2,0⟩,⟨2,8⟩,⟨3,2⟩,⟨3,6⟩,⟨3,10⟩,⟨3,14⟩,⟨4,0⟩,
   ⟨6,4⟩,⟨6,12⟩,⟨8,0⟩,⟨9,0⟩,⟨9,4⟩,⟨9,8⟩,⟨9,12⟩,⟨11,2⟩,⟨11,6⟩,⟨11,10⟩,⟨11,14⟩,⟨12,8⟩]

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
lemma sq16 (x : R16) : x^2 ∈ squares16 := by
  have h : ∀ a b : ZMod 16, (⟨a,b⟩:R16)^2 ∈ squares16 := by decide +kernel
  exact h x.re x.im

def mix (j k : Idx) : Idx := (j.1 ^^ k.1,j.2.1 ^^ k.2.1,j.2.2 ^^ k.2.2)
def vals (o : Bool) (j : Idx) : R16 :=
  let p : R16 := ⟨0,1⟩
  (if o && j.1 && j.2.1 then 9+8*p else
    opt j.1 (9+(if o then 7 else -6)*(p-1))*opt j.2.1 (2+p))*opt j.2.2 (13+8*p)
def first16 (o : Bool) : R16 := if o then ⟨1,12⟩ else ⟨8,11⟩
def last16 (o : Bool) : R16 := if o then ⟨8,15⟩ else ⟨10,8⟩
def satisfies (a b c g h : R16) : Bool :=
  let ok := fun u t : R16 =>
    (squares16.any (fun v => a*u-g*t == b*v)) &&
    (squares16.any (fun w => a*u-h*t == c*w))
  squares16.any (fun z => ok z 1 || ok 1 z)
def sat (o : Bool) (i j : Idx) : Bool :=
  satisfies (vals o i) (vals o j) (vals o (mix i j)) (first16 o) (last16 o)

lemma cert16 : ∀ i j : Idx, sat false i j → sat true i j →
    (i = (false,false,false) ∧ j = (false,false,false)) ∨
    (i = (false,false,true) ∧ j = (true,true,false)) := by
  decide +kernel
end F82
