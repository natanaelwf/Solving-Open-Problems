import Mathlib.Algebra.Order.Ring.Abs
import D1Bound5.BennettRootTransfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-! ## Reduce44 -/

namespace D44
set_option maxHeartbeats 2000000


/-- Positive square roots for the six pairs of a quadruple. -/
def pair (a b : Int) : Prop := ∃ r : Int, 0 < r ∧ r^2 = a*b+1

def quad (a b c d : Int) : Prop :=
  0 < a ∧ a < b ∧ b < c ∧ c < d ∧
  pair a b ∧ pair a c ∧ pair a d ∧ pair b c ∧ pair b d ∧ pair c d

def EvenSeq (a c s e : Int) (v : Nat → Int) : Prop :=
  v 0 = e ∧ v 1 = e+2*c*(s+e*a) ∧
  ∀ i, v (i+2) = (2+4*a*c)*v (i+1)-v i

def Problem44 : Prop := ∀ u a b c d : ℤ, quad u b c d → quad a b c d → u = a

/-- A solution of the two Pell conditions with signed z. -/
def Fibre (a c z x : ℤ) := 0<x ∧ ∃ d : ℤ, z^2=c*d+1 ∧ x^2=a*d+1
def Back (a c s z x : ℤ) := (2*a*c+1)*z-2*c*s*x
def NextX (a c s z x : ℤ) := (2*a*c+1)*x-2*a*s*z

theorem shrink {a c s z x : ℤ} (ha : 0<a) (hac : a<c) (hs : 0<s)
    (es : s^2=a*c+1) (hz : c≤z) (h : Fibre a c z x) :
    let v := Back a c s z x
    let y := NextX a c s z x
    (-c) < v ∧ v < z ∧ Fibre a c v y ∧
    z = (2*a*c+1)*v+2*c*s*y ∧ x = (2*a*c+1)*y+2*a*s*v := by
  intro v y
  obtain ⟨hx,d,ez,ex⟩ := h
  have hc : 0<c := by omega
  have hzp : 0<z := by omega
  have E : c*x^2=a*z^2+(c-a) := by linear_combination c*ex-a*ez
  have lt {u w : ℤ} (hw : 0<w) (H : u^2<w^2) : u<w := by
    by_contra! h'
    linarith only [H,mul_nonneg (sub_nonneg.mpr h') (show 0≤u+w by omega)]
  have hv : -c<v := by
    have : 2*c*s*x < (2*a*c+1)*z+c := by
      apply lt (by positivity)
      have g := mul_le_mul_of_nonneg_left hz (show 0≤2*(2*a*c+1)*c by positivity)
      have k := mul_le_mul_of_nonneg_left hz (show 0≤z+c by positivity)
      have M : (2*c*s*x)^2=4*c*(a*c+1)*(a*z^2+(c-a)) := by rw [←E,←es];ring
      linarith only [M,g,k,show 0<a^2*c^2 by positivity,show 0<a*c by positivity]
    unfold v Back;linarith only [this]
  have hu : v<z := by
    have H : a*z<s*x := by
      apply lt (by positivity)
      have m : (s*x)^2=a*(a*z^2+(c-a))+x^2 := by rw [←E,mul_pow,es];ring
      linarith only [m,sq_nonneg x,mul_pos ha (sub_pos.mpr hac)]
    unfold v Back;linarith only [mul_lt_mul_of_pos_left H hc]
  have hy : 0<y := by
    have H : 2*a*s*z < (2*a*c+1)*x := by
      apply lt (by positivity)
      have M : (2*a*s*z)^2=4*a*(a*c+1)*(c*x^2-(c-a)) := by rw [E,←es];ring
      linarith only [M,sq_nonneg x,mul_pos (show 0<4*a*(a*c+1) by positivity) (sub_pos.mpr hac)]
    unfold y NextX;linarith only [H]
  refine ⟨hv,hu,⟨hy,(2*a*c+1)^2*d+4*a*(a*c+1)+4*c*(a*c+1)*x^2-4*s*(2*a*c+1)*x*z,?_,?_⟩,?_,?_⟩
  · unfold v Back
    linear_combination (2*a*c+1)^2*ez+4*c^2*x^2*es
  · unfold y NextX
    rw [sub_sq,mul_pow (2*a*s) z,ez,mul_pow (2*a) s,es]
    linear_combination ((2*a*c+1)^2-4*a*c*(a*c+1))*ex
  · unfold v y Back NextX;linear_combination 4*a*c*z*es
  · unfold v y Back NextX;linear_combination 4*a*c*x*es
end D44

/-! ## Jump44 -/

namespace D44
set_option maxHeartbeats 1800000

structure Jump (a b s z v : ℤ) : Prop where
  lo : -b<v
  hi : v<z
  same : ∃ i : ℤ,z=v+2*b*i
  line : ∃ y, Fibre a b v y ∧ z=(2*a*b+1)*v+2*b*s*y

theorem jump {a b s z x : ℤ} (ha : 0<a) (hab : a<b) (hs : 0<s) (es : s^2=a*b+1)
    (hz : b≤z) (h : Fibre a b z x) : ∃ v, Jump a b s z v := by
  obtain ⟨hl,hu,hy,e,_⟩ := shrink ha hab hs es hz h
  exact ⟨_,hl,hu,⟨s*x-a*z,by unfold Back;ring⟩,_,hy,e⟩

theorem jumpPos {a b s z v : ℤ} (ha : 0<a) (hab : a<b) (_hs : 0<s)
    (es : s^2=a*b+1) (hz : 2*b^2<z) (j : Jump a b s z v) : 0<v := by
  obtain ⟨y,⟨hy,d,ev,ey⟩,e⟩ := j.line
  have hb := ha.trans hab
  have he : z^2-2*z*(2*a*b+1)*v= -v^2+4*b*(a*b+1)*(b-a) := by
    have k : (2*b*s*y)^2=4*b^2*(a*b+1)*(a*d+1) := by rw [←es,←ey];ring
    rw [e]
    linear_combination k - 4*a*b*(a*b+1)*ev
  by_contra! bad
  have zp : 0<z := by nlinarith
  have hq : a*b+1≤b^2 := by nlinarith
  have m := mul_le_mul_of_nonneg_right hq (sub_pos.mpr hab).le
  have m' := mul_le_mul_of_nonneg_left m hb.le
  have l := mul_pos (sub_pos.mpr hz) (show 0<z+2*b^2 by linarith [sq_nonneg b])
  have p := mul_nonpos_of_nonneg_of_nonpos (show 0≤2*z*(2*a*b+1) by positivity) bad
  linarith only [he,sq_nonneg v,m',l,p,show 0<b^3 by positivity,mul_le_mul_of_nonneg_left (show 1≤a by omega) (show 0≤b^3 by positivity),
    mul_le_mul_of_nonneg_left (show 1≤b by omega) (sq_nonneg b)]

theorem jumpBound {a b s z v : ℤ} (ha : 0<a) (hab : a<b) (hs : 0<s) (es : s^2=a*b+1)
    (hv : 0≤v) (j : Jump a b s z v) :
    4*a*b*v<z ∧ 2*b*s≤z := by
  obtain ⟨y,⟨hy,d,ev,ey⟩,e⟩ := j.line
  have hb := ha.trans hab
  have h : a*v<s*y := by
    have m : (s*y)^2=a*(a*v^2+(b-a))+y^2 := by rw [mul_pow,es,ey,ev];ring
    by_contra! he
    linarith only [m,sq_nonneg y,mul_pos ha (sub_pos.mpr hab),mul_nonneg (sub_nonneg.mpr he)
      (show 0≤s*y+a*v by positivity)]
  constructor
  · linarith only [e,hv,mul_lt_mul_of_pos_left h hb]
  · linarith only [e,show 0≤(2*a*b+1)*v by positivity,
      mul_le_mul_of_nonneg_left (show 1≤y by omega) (show 0≤2*b*s by positivity)]

theorem jumpUnique {b z v w : ℤ} (hb : 0<b) (hv : -b<v) (hv' : v<b) (hw : -b<w) (hw' : w<b)
    (h : ∃ i : ℤ,z=v+2*b*i) (g : ∃ i : ℤ,z=w+2*b*i) : v=w := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj⟩ := g
  rcases lt_trichotomy i j with L|L|L
  · linarith only [hi,hj,hw,hv',mul_le_mul_of_nonneg_left (show i+1≤j by omega) hb.le]
  · subst j;omega
  · linarith only [hi,hj,hv,hw',mul_le_mul_of_nonneg_left (show j+1≤ i by omega) hb.le]
end D44

/-! ## Gap44 -/

namespace D44
set_option maxHeartbeats 2000000
theorem jumpDifferent {u a b p r t v : ℤ} (hu : 0<u) (hua : u<a) (hab : a<b)
    (hp : 0<p) (hr : 0<r) (ep : p^2=u*b+1) (er : r^2=a*b+1)
    (hv : 0<v) (h : Jump u b p t v) (g : Jump a b r t v) : False := by
  obtain ⟨x,⟨hx,c,ev,ex⟩,et⟩ := h.line
  obtain ⟨y,⟨hy,d,ev',ey⟩,et'⟩ := g.line
  have hb := hu.trans (hua.trans hab)
  have cd : c=d := mul_left_cancel₀ hb.ne' (by linarith only [ev,ev'])
  subst d
  have cp : 0≤c := by
    by_contra! hh
    linarith only [sq_nonneg v,ev,mul_le_mul_of_nonneg_left (show c≤ -1 by omega) hb.le,show 1<b by omega]
  have xy : x≤y := by nlinarith [mul_le_mul_of_nonneg_right hua.le cp]
  have pr : p≤r := by nlinarith [mul_lt_mul_of_pos_right hua hb]
  have m : 2*b*p*x≤2*b*r*y := by gcongr
  linarith only [m,et,et',mul_lt_mul_of_pos_right hua (show 0<b*v by positivity)]

/-- A forbidden interval for *two triples*. No fourth element is needed. -/
theorem gap {u a b c : ℤ} (hu : 0<u) (hua : u<a) (hab : a<b)
    (ub : pair u b) (uc : pair u c) (ab : pair a b) (ac : pair a c) (bc : pair b c)
    (low : 4*b^3≤c) (high : c<16*a^2*b^3) (top : c<64*b^4) : False := by
  obtain ⟨p,hp,ep⟩ := ub
  obtain ⟨r,hr,er⟩ := ab
  obtain ⟨s,hs,es⟩ := ac
  obtain ⟨q,hq,eq⟩ := uc
  obtain ⟨t,ht,et⟩ := bc
  have ha := hu.trans hua
  have hb := ha.trans hab
  have hub := hua.trans hab
  have h1 : 2*b^2<t := by
    by_contra! H
    linarith only [et,mul_le_mul_of_nonneg_left low hb.le,
      mul_nonneg (sub_nonneg.mpr H) (show 0≤2*b^2+t by positivity)]
  have h2 : t≤4*a*b^2 := by
    by_contra! H
    linarith only [et,mul_le_mul_of_nonneg_left (show c+1≤16*a^2*b^3 by omega) hb.le,
      mul_pos (sub_pos.mpr H) (show 0<t+4*a*b^2 by positivity),hb,show 1≤b by omega]
  have tb : b≤t := by nlinarith
  obtain ⟨v,j⟩ := jump ha hab hr er tb ⟨hs,c,et,es⟩
  obtain ⟨w,k⟩ := jump hu hub hp ep tb ⟨hq,c,et,eq⟩
  have vp := jumpPos ha hab hr er h1 j
  have wp := jumpPos hu hub hp ep h1 k
  have vb : v<b := by
    by_contra! H
    linarith only [h2,(jumpBound ha hab hr er vp.le j).1,
      mul_le_mul_of_nonneg_left H (show 0≤4*a*b by positivity)]
  by_cases wb : w<b
  · have e := jumpUnique hb j.lo vb k.lo wb j.same k.same
    subst w
    exact jumpDifferent hu hua hab hp hr ep er vp k j
  have w2 : w^2≤4*b^3 := by
    have m := (jumpBound hu hub hp ep wp.le k).1
    have M : 4*b*w<t := by linarith only [m,mul_le_mul_of_nonneg_right (show 1≤u by omega) (show 0≤b*w by positivity)]
    apply le_of_mul_le_mul_left _ (show 0<16*b^2 by positivity)
    linarith only [et,mul_le_mul_of_nonneg_left (show c+1≤64*b^4 by omega) hb.le,
      mul_pos (sub_pos.mpr M) (show 0<t+4*b*w by positivity),show 1≤b by omega]
  obtain ⟨y,f,_⟩ := k.line
  obtain ⟨m,l⟩ := jump hu hub hp ep (not_lt.mp wb) f
  have mn : m<0 := by
    by_contra! H
    have M := (jumpBound hu hub hp ep H l).2
    have bq : b<p^2 := by nlinarith
    linarith only [w2,mul_lt_mul_of_pos_left bq (show 0<b^2 by positivity),
      mul_nonneg (sub_nonneg.mpr M) (show 0≤w+2*b*p by positivity)]
  obtain ⟨i,hi⟩ := k.same
  obtain ⟨n,hn⟩ := l.same
  have vm := jumpUnique hb j.lo vb l.lo (show m<b by omega) j.same ⟨i+n,by linarith only [hi,hn]⟩
  omega

end D44

/-! ## Regular44 -/

namespace D44
set_option maxHeartbeats 2400000
def Reg (u a b c : ℤ) := (b+c-u-a)^2=4*(u*a+1)*(b*c+1)
theorem identity {a b s z v : ℤ} (es : s^2=a*b+1) (j : Jump a b s z v) :
    (z-v)^2-4*b^2+4*b*a*(a*b-(b^2+z*v-1))=0 := by
  obtain ⟨y,⟨_,d,ev,ey⟩,e⟩ := j.line
  have k : (2*b*s*y)^2=4*b^2*(a*b+1)*(a*d+1) := by rw [←es,←ey];ring
  rw [e]
  linear_combination k - 4*a*b*(a*b+1)*ev

theorem regularJump {u a b c p r t v : ℤ} (hu : 0<u) (hua : u<a) (hab : a<b)
    (ep : p^2=u*b+1) (er : r^2=a*b+1) (et : t^2=b*c+1)
    (h : Jump u b p t v) (g : Jump a b r t v) : pair u a ∧ Reg u a b c := by
  have hb := hu.trans (hua.trans hab)
  have f := identity ep h
  have k := identity er g
  have q : b*(u+a)=b^2+t*v-1 := by
    apply mul_left_cancel₀ (show 4*b*(a-u)≠0 by have := sub_pos.mpr hua;positivity)
    linear_combination k-f
  obtain ⟨i,hi⟩ := h.same
  have I : i^2=u*a+1 := by
    apply mul_left_cancel₀ (show 4*b^2≠0 by positivity)
    linear_combination f - 4*b*u*q - (t-v+2*b*i)*hi
  have ip : 0< i := by
    by_contra! H
    linarith only [hi,h.hi,mul_nonpos_of_nonneg_of_nonpos hb.le H]
  have E : b+c-u-a=2*i*t := by
    apply mul_left_cancel₀ hb.ne'
    linear_combination -q-et+t*hi
  exact ⟨⟨i,ip,I⟩,by unfold Reg;rw [E,mul_pow,mul_pow,I,et];ring⟩

theorem modest {u a b c : ℤ} (hu : 0<u) (hua : u<a) (hab : a<b) (hbc : b<c)
    (ub : pair u b) (uc : pair u c) (ab : pair a b) (ac : pair a c) (bc : pair b c)
    (low : c<4*b^3) : pair u a ∧ Reg u a b c := by
  obtain ⟨p,hp,ep⟩ := ub
  obtain ⟨r,hr,er⟩ := ab
  obtain ⟨s,hs,es⟩ := ac
  obtain ⟨q,hq,eq⟩ := uc
  obtain ⟨t,ht,et⟩ := bc
  have ha := hu.trans hua
  have hb := ha.trans hab
  have hub := hua.trans hab
  have h1 : t≤2*b^2 := by
    by_contra! H
    linarith only [et,mul_le_mul_of_nonneg_left (show c+1≤4*b^3 by omega) hb.le,
      mul_pos (sub_pos.mpr H) (show 0<t+2*b^2 by positivity),show 1≤b by omega]
  have tb : b≤t := by nlinarith [mul_lt_mul_of_pos_left hbc hb]
  obtain ⟨v,j⟩ := jump ha hab hr er tb ⟨hs,c,et,es⟩
  obtain ⟨w,k⟩ := jump hu hub hp ep tb ⟨hq,c,et,eq⟩
  have small {m l n : ℤ} (hm : 0<m) (hmb : m<b) (hl : 0<l) (el : l^2=m*b+1)
      (J : Jump m b l t n) : n<b := by
    by_contra! H
    have P := (jumpBound hm hmb hl el (by omega) J).1
    linarith only [P,h1,mul_le_mul_of_nonneg_left H (show 0≤m*b by positivity),
      mul_le_mul_of_nonneg_right (show 1≤m by omega) (sq_nonneg b),sq_nonneg b]
  have e := jumpUnique hb j.lo (small ha hab hr er j) k.lo (small hu hub hp ep k) j.same k.same
  subst w
  exact regularJump hu hua hab ep er et k j

theorem regularBelow {u a b c : ℤ} (hu : 0<u) (hua : u<a) (hab : a<b) (hbc : b<c)
    (ub : pair u b) (uc : pair u c) (ab : pair a b) (ac : pair a c) (bc : pair b c)
    (high : c<16*a^2*b^3) (top : c<64*b^4) : pair u a ∧ Reg u a b c := by
  rcases lt_or_ge c (4*b^3) with L|L
  · exact modest hu hua hab hbc ub uc ab ac bc L
  · exact (gap hu hua hab ub uc ab ac bc L high top).elim
end D44

/-! ## New44 -/

namespace D44

theorem uniqueRegular {u a b c d : ℤ} (hu : 0<u) (hua : u<a) (hab : a<b) (hbc : b<c)
    (hcd : c<d) (f : Reg u b c d) (g : Reg a b c d) : False := by
  unfold Reg at f g
  have hb : 0<b := by omega
  have hc : 0<c := by omega
  have hd : 0<d := by omega
  have e : (c+d-a-b)^2<(c+d-u-b)^2 := by
    linarith only [mul_pos (sub_pos.mpr hua) (show 0<2*c+2*d-a-u-2*b by omega)]
  linarith only [e,f,g,mul_pos (mul_pos (sub_pos.mpr hua) hb) (show 0<c*d+1 by positivity)]

/-- Unconditional restriction on the largest entry of any putative counterexample. -/
theorem largeLast {u a b c d : ℤ} (hua : u<a) (f : quad u b c d) (g : quad a b c d) :
    16*b^2*c^3≤d ∨ 64*c^4≤d := by
  obtain ⟨hu,hub,bc,cd,_,uc,ud,p,q,r⟩ := f
  obtain ⟨ha,hab,_,_,_,ac,ad,_⟩ := g
  by_contra! h
  exact uniqueRegular hu hua hab bc cd
    (regularBelow hu hub bc cd uc ud p q r h.1 h.2).2
    (regularBelow ha hab bc cd ac ad p q r h.1 h.2).2

theorem range44 {u a b c d : ℤ} (f : quad u b c d) (g : quad a b c d)
    (h : d<16*b^2*c^3) (k : d<64*c^4) : u=a := by
  rcases lt_trichotomy u a with H|H|H
  · have := largeLast H f g;omega
  · exact H
  · have := largeLast H g f;omega

end D44

/-! ## Orbit44 -/

namespace D44
set_option maxHeartbeats 1500000
def runP (a c s z x : ℤ) : ℕ → ℤ × ℤ
  | 0 => (z,x)
  | k+1 =>
    let p := runP a c s z x k
    ((2*a*c+1)*p.1+2*c*s*p.2,(2*a*c+1)*p.2+2*a*s*p.1)

theorem runMod (a c s z x : ℤ) (k : ℕ) :
    ∃ i : ℤ, (runP a c s z x k).1=z+2*c*i := by
  induction k with
  | zero => exact ⟨0,by simp [runP]⟩
  | succ k ih =>
    obtain ⟨i,hi⟩ := ih
    refine ⟨i+a*(z+2*c*i)+s*(runP a c s z x k).2,?_⟩
    simp only [runP,hi];ring

theorem runEven {a c s e : ℤ} (es : s^2=a*c+1) :
    EvenSeq a c s e (fun k => (runP a c s e 1 k).1) := by
  refine ⟨rfl,by simp only [runP];ring,?_⟩
  intro i
  simp only [runP]
  linear_combination 4*a*c*(runP a c s e 1 i).1*es

theorem orbit {a c s : ℤ} (ha : 0<a) (hac : a<c) (hs : 0<s) (es : s^2=a*c+1)
    (N : ℕ) {z x : ℤ} (lo : -c<z) (hi : z≤N) (h : Fibre a c z x) :
    ∃ v y : ℤ, -c<v ∧ v<c ∧ Fibre a c v y ∧ ∃ k, runP a c s v y k=(z,x) := by
  induction N generalizing z x with
  | zero => exact ⟨z,x,lo,by omega,h,0,rfl⟩
  | succ n ih =>
    by_cases h' : z<c
    · exact ⟨z,x,lo,h',h,0,rfl⟩
    obtain ⟨hl,hu,f,e,g⟩ := shrink ha hac hs es (not_lt.mp h') h
    obtain ⟨v,y,hv,hv',hy,k,hk⟩ := ih hl (by omega) f
    exact ⟨v,y,hv,hv',hy,k+1,by simp only [runP,hk,←e,←g]⟩

end D44

/-! ## Common44 -/

namespace D44
set_option maxHeartbeats 2200000

def Res (p x v : ℤ) := -p<v ∧ v<p ∧ ∃ i : ℤ, x=v+2*p*i

def Basic (p c z : ℤ) (e : ℤ) := ∃ s x : ℤ, 0<s ∧ s^2=p*c+1 ∧
    0<x ∧ ∃ k : ℕ, 0<k ∧ runP p c s e 1 k=(z,x)

theorem secondRes (p c s v y : ℤ) (k : ℕ) :
    ∃ i : ℤ, (runP p c s v y k).2=y+2*p*i := by
  induction k with
  | zero => exact ⟨0,by simp [runP]⟩
  | succ k ih =>
    obtain ⟨i,hi⟩ := ih
    refine ⟨i+c*(y+2*p*i)+s*(runP p c s v y k).1,?_⟩
    simp only [runP,hi];ring

theorem descend {p c d z : ℤ} (hp : 0<p) (hpc : p<c)
    (pc : pair p c) (pd : pair p d) (hz : c<z) (ez : z^2=c*d+1) :
    ∃ v w : ℤ, Res c z v ∧ v^2=c*w+1 ∧ pair p w ∧
    (w=0 → Basic p c z v ∧ ∃ x i : ℤ, 0<x ∧ x^2=p*d+1 ∧ x=1+2*p*i) := by
  obtain ⟨s,hs,es⟩ := pc
  obtain ⟨x,hx,ex⟩ := pd
  obtain ⟨v,y,lo,hi,⟨hy,w,ev,ey⟩,k,hk⟩ :=
    orbit hp hpc hs es z.toNat (by omega) (by omega) ⟨hx,d,ez,ex⟩
  obtain ⟨i,ei⟩ := runMod p c s v y k
  rw [hk] at ei
  refine ⟨v,w,⟨lo,hi,i,ei⟩,ev,⟨y,hy,ey⟩,?_⟩
  intro hw
  rw [hw,mul_zero,zero_add] at ey
  have one : y=1 := by nlinarith
  subst y
  have kk : k≠0 := by
    intro h
    rw [h,runP] at hk
    have : v=z := congrArg Prod.fst hk
    omega
  obtain ⟨j,ej⟩ := secondRes p c s v 1 k
  rw [hk] at ej
  exact ⟨⟨s,x,hs,es,hx,k,by omega,hk⟩,x,j,hx,ex,ej⟩

theorem matchRes {c z v v' w w' : ℤ} (hc : 0<c)
    (r : Res c z v) (r' : Res c z v') (f : v^2=c*w+1) (g : v'^2=c*w'+1) :
    v=v' ∧ w=w' := by
  have h := jumpUnique hc r.1 r.2.1 r'.1 r'.2.1 r.2.2 r'.2.2
  subst v'
  exact ⟨rfl,mul_left_cancel₀ hc.ne' (by linarith only [f,g])⟩

def ZeroOrbit (u a b c d : ℤ) := ∃ z e : ℤ, c<z ∧ z^2=c*d+1 ∧ (e=1 ∨ e= -1) ∧
  ∀ p : ℤ, p=u ∨ p=a ∨ p=b → Basic p c z e ∧
    ∃ x i : ℤ, 0<x ∧ x^2=p*d+1 ∧ x=1+2*p*i

def Extra (u a b c w : ℤ) := 0<w ∧ w<c ∧ pair u w ∧ pair a w ∧ pair b w ∧ pair c w

theorem reduction {u a b c d : ℤ} (f : quad u b c d) (g : quad a b c d) :
    ZeroOrbit u a b c d ∨ ∃ w, Extra u a b c w := by
  obtain ⟨hu,hub,bc,cd,_,uc,ud,bc',bd,z,hz,ez⟩ := f
  obtain ⟨ha,hab,_,_,_,ac,ad,_⟩ := g
  have hb := hu.trans hub
  have hc := hb.trans bc
  have cz : c<z := by nlinarith [mul_lt_mul_of_pos_left cd hc]
  obtain ⟨v,w,r,e,h,k⟩ := descend hu (hub.trans bc) uc ud cz ez
  obtain ⟨v',w',r',e',h',k'⟩ := descend ha (hab.trans bc) ac ad cz ez
  obtain ⟨v'',w'',r'',e'',h'',k''⟩ := descend hb bc bc' bd cz ez
  obtain ⟨rfl,rfl⟩ := matchRes hc r' r e' e
  obtain ⟨rfl,rfl⟩ := matchRes hc r'' r' e'' e'
  by_cases H : w''=0
  · left
    refine ⟨z,v'',cz,ez,by rw [H,mul_zero,zero_add] at e'';simpa using e'',?_⟩
    rintro p (rfl|rfl|rfl)
    · exact k H
    · exact k' H
    · exact k'' H
  right
  have wp : 0<w'' := by
    by_contra! n
    linarith only [e'',sq_nonneg v'',mul_le_mul_of_nonneg_left (show w''≤ -1 by omega) hc.le,show 1<c by omega]
  have wc : w''<c := by
    by_contra! n
    linarith only [e'',mul_le_mul_of_nonneg_left n hc.le,
      mul_pos (show 0<c-v'' by have := r''.2.1;omega) (show 0<c+v'' by have := r''.1;omega)]
  refine ⟨w'',wp,wc,h,h',h'',|v''|,abs_pos.mpr ?_,by rw [sq_abs,e'']⟩
  intro ho
  linarith only [ho,e'',mul_pos hc wp,show v''^2=0 by simp [ho]]
end D44

/-! ## Pure44 -/

namespace D44
set_option maxHeartbeats 1400000

theorem symmetry {p q r s : ℤ} (h : Reg p q r s) : Reg q p r s ∧ Reg r q p s := by
  unfold Reg at *
  constructor <;> linear_combination h

theorem uniqueLow {u v a b c : ℤ} (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (hu : u<c) (hv : v<c) (h : Reg u a b c) (g : Reg v a b c) : u=v := by
  apply mul_right_cancel₀ (show 2*(a+b+c)+4*a*b*c-u-v≠0 by
    have := show 0<4*a*b*c by positivity
    omega)
  unfold Reg at *
  linear_combination g-h

theorem different {a b : ℤ} (h : 0<a) (hab : pair a b) : a≠b := by
  rintro rfl
  obtain ⟨s,hs,e⟩ := hab
  have : a<s := by nlinarith
  nlinarith [show a+1≤s by omega]

theorem flip {a b : ℤ} (f : pair a b) : pair b a := by
  obtain ⟨s,h,e⟩ := f
  exact ⟨s,h,by rw [mul_comm b,e]⟩

theorem noExtra {u a b c d w : ℤ} (hua : u<a) (f : quad u b c d)
    (g : quad a b c d) (low : c<4*b^3) (h : Extra u a b c w) : False := by
  obtain ⟨hu,hub,bc,_,ub,uc,_,t,_⟩ := f
  obtain ⟨ha,hab,_,_,ab,ac,_⟩ := g
  obtain ⟨hw,wc,uw,aw,bw,cw⟩ := h
  have hb := ha.trans hab
  have hc := hb.trans bc
  obtain ⟨ua,r⟩ := modest hu hua hab bc ub uc ab ac t low
  rcases lt_or_gt_of_ne (different hb bw) with L|L
  · have lo : c<4*w^3 := low.trans (by gcongr)
    have e := (modest hu hua (hab.trans L) wc uw uc aw ac (flip cw) lo).2
    exact L.ne (uniqueLow ha hu hc bc wc (symmetry r).2 (symmetry e).2)
  have e : Reg w a b c := by
    rcases lt_or_gt_of_ne (different ha aw) with M|M
    · exact (symmetry (modest ha M L bc ab ac (flip bw) (flip cw) t low).2).1
    · exact (modest hw M hab bc (flip bw) (flip cw) ab ac t low).2
  exact different hu uw (uniqueLow ha hb hc (hub.trans bc) wc r e)

theorem pureSmall {u a b c d : ℤ} (hua : u<a) (f : quad u b c d)
    (g : quad a b c d) (low : c<4*b^3) : ZeroOrbit u a b c d := by
  rcases reduction f g with k|⟨w,h⟩
  · exact k
  · exact (noExtra hua f g low h).elim

def Bad (u a b c d : ℤ) := u<a ∧ quad u b c d ∧ quad a b c d

theorem smaller {u a b c d w : ℤ} (h : Bad u a b c d) (w' : Extra u a b c w)
    (big : a≤w) : ∃ b' c', Bad u a b' c' c := by
  obtain ⟨hua,⟨hu,hub,bc,_,ub,uc,_,t,_⟩,ha,hab,_,_,ab,ac,_⟩ := h
  obtain ⟨hw,wc,uw,aw,bw,cw⟩ := w'
  have law := lt_of_le_of_ne big (different ha aw)
  rcases lt_or_gt_of_ne (different (ha.trans hab) bw) with L|L
  · exact ⟨b,w,hua,⟨hu,hub,L,wc,ub,uw,uc,bw,t,flip cw⟩,ha,hab,L,wc,ab,aw,ac,bw,t,flip cw⟩
  · exact ⟨w,b,hua,⟨hu,hua.trans law,L,bc,uw,ub,uc,flip bw,flip cw,t⟩,
      ha,law,L,bc,aw,ab,ac,flip bw,flip cw,t⟩

theorem removeExtra {u a b c d : ℤ} (h : Bad u a b c d) :
    ∃ b' c' d', Bad u a b' c' d' ∧ d'≤d ∧
    (ZeroOrbit u a b' c' d' ∨ ∃ w, Extra u a b' c' w ∧ w<a ∧ 4*b'^3≤c') := by
  have ind (n : ℕ) {b c d : ℤ} (hd : d≤n) (k : Bad u a b c d) :
      ∃ b' c' d', Bad u a b' c' d' ∧ d'≤d ∧
      (ZeroOrbit u a b' c' d' ∨ ∃ w, Extra u a b' c' w ∧ w<a ∧ 4*b'^3≤c') := by
    induction n generalizing b c d with
    | zero =>
      obtain ⟨_,⟨_,_,_,_,_⟩,_⟩ := k
      omega
    | succ n ih =>
      rcases reduction k.2.1 k.2.2 with m|⟨w,m⟩
      · exact ⟨b,c,d,k,le_rfl,.inl m⟩
      rcases lt_or_ge w a with wa|wa
      · exact ⟨b,c,d,k,le_rfl,.inr ⟨w,m,wa,le_of_not_gt fun low =>
          noExtra k.1 k.2.1 k.2.2 low m⟩⟩
      have cd := k.2.1.2.2.2.1
      obtain ⟨B,C,K⟩ := smaller k m wa
      obtain ⟨b',c',d',H,D,F⟩ := ih (by omega : c≤n) K
      exact ⟨b',c',d',H,by omega,F⟩
  exact ind d.toNat (by omega) h
end D44

/-! ## Wide44 -/

namespace D44
set_option maxHeartbeats 1800000

theorem stepMax {p b s z v : ℤ} (hp : 0<p) (hb : p<b) (hs : 0<s) (es : s^2=p*b+1)
    (hv : 0<v) (j : Jump p b s z v) : z≤4*b^2*v := by
  obtain ⟨y,⟨hy,d,ev,ey⟩,e⟩ := j.line
  have bp := hp.trans hb
  have hd : 0≤d := by
    by_contra! h
    nlinarith [mul_neg_of_pos_of_neg bp h]
  have sy : s≤b := by nlinarith
  have vy : y≤v := by nlinarith [mul_le_mul_of_nonneg_right hb.le hd]
  have m : 2*b*s*y≤2*b*b*v := by gcongr
  linarith only [e,m,mul_le_mul_of_nonneg_right (show 2*p*b+1≤2*b*b by nlinarith) hv.le]

theorem shortJump {u a b p r t v : ℤ} (hu : 0<u) (hua : u<a) (hab : a<b)
    (hp : 0<p) (hr : 0<r) (ep : p^2=u*b+1) (er : r^2=a*b+1)
    (vp : 0<v) (j : Jump a b r t v) (vb : v<b)
    (uc : ∃ x, Fibre u b t x) : False := by
  obtain ⟨x,f⟩ := uc
  have ha := hu.trans hua
  have hb := ha.trans hab
  have ub := hua.trans hab
  have low := (jumpBound ha hab hr er vp.le j).2
  have tb : b≤t := by nlinarith
  obtain ⟨w,k⟩ := jump hu ub hp ep tb f
  by_cases wb : w<b
  · have e := jumpUnique hb j.lo vb k.lo wb j.same k.same
    subst w
    exact jumpDifferent hu hua hab hp hr ep er vp k j
  obtain ⟨y,g,_⟩ := k.line
  obtain ⟨m,l⟩ := jump hu ub hp ep (not_lt.mp wb) g
  have vm : v≤m := by
    by_contra! H
    obtain ⟨i,hi⟩ := k.same
    obtain ⟨n,hn⟩ := l.same
    have := jumpUnique hb j.lo vb l.lo (H.trans vb) j.same ⟨i+n,by linarith only [hi,hn]⟩
    omega
  have mp := vp.trans_le vm
  have wp := hb.trans_le (not_lt.mp wb)
  have l1 := (jumpBound hu ub hp ep mp.le l).1
  have l2 := (jumpBound hu ub hp ep wp.le k).1
  have m1 : 4*b*v<w := by
    linarith only [l1,mul_le_mul_of_nonneg_left vm hb.le,
      mul_le_mul_of_nonneg_right (show 1≤u by omega) (show 0≤b*m by positivity)]
  have m2 : 4*b*w<t := by
    linarith only [l2,mul_le_mul_of_nonneg_right (show 1≤u by omega) (show 0≤b*w by positivity)]
  linarith only [stepMax ha hab hr er vp j,m2,mul_lt_mul_of_pos_left m1 hb,show 0<b^2*v by positivity]

theorem regularWide {u a b c : ℤ} (hu : 0<u) (hua : u<a) (hab : a<b) (hbc : b<c)
    (ub : pair u b) (uc : pair u c) (ab : pair a b) (ac : pair a c) (bc : pair b c)
    (high : c<16*a^2*b^3) : pair u a ∧ Reg u a b c := by
  rcases lt_or_ge c (4*b^3) with L|low
  · exact modest hu hua hab hbc ub uc ab ac bc L
  obtain ⟨p,hp,ep⟩ := ub
  obtain ⟨r,hr,er⟩ := ab
  obtain ⟨s,hs,es⟩ := ac
  obtain ⟨q,hq,eq⟩ := uc
  obtain ⟨t,ht,et⟩ := bc
  have ha := hu.trans hua
  have hb := ha.trans hab
  have h1 : 2*b^2<t := by
    by_contra! H
    linarith only [et,mul_le_mul_of_nonneg_left low hb.le,
      mul_nonneg (sub_nonneg.mpr H) (show 0≤2*b^2+t by positivity)]
  have h2 : t≤4*a*b^2 := by
    by_contra! H
    linarith only [et,mul_le_mul_of_nonneg_left (show c+1≤16*a^2*b^3 by omega) hb.le,
      mul_pos (sub_pos.mpr H) (show 0<t+4*a*b^2 by positivity),hb,show 1≤b by omega]
  have tb : b≤t := by nlinarith
  obtain ⟨v,j⟩ := jump ha hab hr er tb ⟨hs,c,et,es⟩
  have vp := jumpPos ha hab hr er h1 j
  have vb : v<b := by
    by_contra! H
    linarith only [h2,(jumpBound ha hab hr er vp.le j).1,
      mul_le_mul_of_nonneg_left H (show 0≤4*a*b by positivity)]
  exact (shortJump hu hua hab hp hr ep er vp j vb ⟨q,hq,c,et,eq⟩).elim

theorem wideLast {u a b c d : ℤ} (h : Bad u a b c d) : 16*b^2*c^3≤d := by
  obtain ⟨hua,⟨hu,hub,bc,cd,_,uc,ud,p,q,r⟩,ha,hab,_,_,_,ac,ad,_⟩ := h
  by_contra! e
  exact uniqueRegular hu hua hab bc cd
    (regularWide hu hub bc cd uc ud p q r e).2
    (regularWide ha hab bc cd ac ad p q r e).2
end D44

/-! ## Initial44 -/

namespace D44
set_option maxHeartbeats 2000000

theorem smallOrBig {u a b c d : ℤ} (h : Bad u a b c d) :
    (4*b<c ∧ c<4*b^3 ∧ pair u a ∧ Reg u a b c) ∨ 16*a^2*b^3≤c := by
  obtain ⟨hua,⟨hu,_,_,_,ub,uc,_⟩,ha,hab,bc,_,ab,ac,_,t,_⟩ := h
  have hb := ha.trans hab
  have hc := hb.trans bc
  rcases lt_or_ge c (16*a^2*b^3) with H|H
  · obtain ⟨e,r⟩ := regularWide hu hua hab bc ub uc ab ac t H
    have h1 : b+c-u-a<b+c := by omega
    have h2 : 0<b+c-u-a := by omega
    have h4 : (b+c)^2>4*(u*a+1)*b*c := by
      unfold Reg at r
      linarith only [r,mul_pos (sub_pos.mpr h1) (show 0<b+c+(b+c-u-a) by omega),mul_pos hu ha]
    have h5 : 4*b*(u*a+1)<3*b+c := by
      apply lt_of_mul_lt_mul_right _ hc.le
      linarith only [h4,mul_lt_mul_of_pos_left bc hb]
    have h6 : 4*b<c := by nlinarith [mul_le_mul_of_nonneg_left (show 1≤u*a by nlinarith) hb.le]
    have l : c<4*b^3 := by
      by_contra! cc
      obtain ⟨p,hp,ep⟩ := ub
      obtain ⟨s,hs,es⟩ := ab
      obtain ⟨x,hx,ex⟩ := ac
      obtain ⟨y,hy,ey⟩ := uc
      obtain ⟨z,hz,ez⟩ := t
      have m : 2*b^2<z := by nlinarith [mul_le_mul_of_nonneg_left cc hb.le]
      have n : z≤4*a*b^2 := by
        by_contra! M
        linarith only [ez,mul_le_mul_of_nonneg_left (show c+1≤16*a^2*b^3 by omega) hb.le,
          mul_pos (sub_pos.mpr M) (show 0<z+4*a*b^2 by positivity),show 1≤b by omega]
      obtain ⟨v,j⟩ := jump ha hab hs es (by nlinarith : b≤z) ⟨hx,c,ez,ex⟩
      have vp := jumpPos ha hab hs es m j
      have vb : v<b := by
        by_contra! V
        linarith only [n,(jumpBound ha hab hs es vp.le j).1,
          mul_le_mul_of_nonneg_left V (show 0≤4*a*b by positivity)]
      exact shortJump hu hua hab hp hs ep es vp j vb ⟨y,hy,c,ez,ey⟩
    exact .inl ⟨h6,l,e,r⟩
  · exact .inr H

theorem seedSize {u a b c d w : ℤ} (h : Bad u a b c d)
    (hw : w=0 ∨ Extra u a b c w) : 4*b+4*b^2*w<c := by
  have ha := h.2.2.1
  have ab := h.2.2.2.1
  have hb := ha.trans ab
  rcases smallOrBig h with ⟨B,L,_⟩|C
  · rcases hw with rfl|f
    · simpa using B
    · exact (noExtra h.1 h.2.1 h.2.2 L f).elim
  have key {p q : ℤ} (hp : 0<p) (hq : 0<q) : 4*q+4*q^2*p<16*p^2*q^3 := by
    have h1 : 1≤p*q := by nlinarith
    have m := mul_le_mul_of_nonneg_left h1 hq.le
    have n := mul_le_mul_of_nonneg_left h1 (show 0≤p*q^2 by positivity)
    linarith only [m,n,hq]
  rcases hw with rfl|f
  · linarith only [C,key ha hb,show 0<b^2*a by positivity]
  have wp := f.1
  rcases le_or_gt w a with H|H
  · linarith only [C,key ha hb,mul_le_mul_of_nonneg_left H (sq_nonneg b)]
  obtain ⟨hua,⟨hu,hub,bc,_,ub,uc,_⟩,_,_,_,_,pa,ac,_,t,_⟩ := h
  obtain ⟨_,wc,uw,aw,bw,cw⟩ := f
  rcases lt_or_gt_of_ne (different hb bw) with L|L
  · have upper := wideLast (show Bad u a b w c from
      ⟨hua,⟨hu,hub,L,wc,ub,uw,uc,bw,t,flip cw⟩,ha,ab,L,wc,pa,aw,ac,bw,t,flip cw⟩)
    have h1 : 4*b+4*b^2*w≤4*w+4*w^2*b := by
      linarith only [L,mul_lt_mul_of_pos_left L (show 0<b*w by positivity)]
    exact h1.trans_lt ((key hb wp).trans_le upper)
  · have upper := wideLast (show Bad u a w b c from
      ⟨hua,⟨hu,hua.trans H,L,bc,uw,ub,uc,flip bw,flip cw,t⟩,ha,H,L,bc,aw,pa,ac,flip bw,flip cw,t⟩)
    exact (key wp hb).trans_le upper
end D44

/-! ## Progress44 -/

namespace D44
set_option maxHeartbeats 1700000

structure Row (p c z v w : ℤ) (k : ℕ) (V : ℕ → ℤ) : Prop where
  hp : 0<p
  pc : p<c
  hw : 0≤w
  lo : -c<v
  hi : v<c
  ev : v^2=c*w+1
  first : ∃ s i, 0<s ∧ s^2=p*c+1 ∧ 0< i ∧ V 1=v+2*c*i ∧
    i^2-2*p*v*i=p*(c+w-p)+1 ∧ Jump p c s (V 1) v
  start : V 0=v
  recu : ∀ i, V (i+2)=(2+4*p*c)*V (i+1)-V i
  last : V k=z
  index : 0<k

theorem getRow {p c d z : ℤ} (hp : 0<p) (pc : p<c)
    (sc : pair p c) (pd : pair p d) (hz : c<z) (ez : z^2=c*d+1) :
    ∃ v w k V, Res c z v ∧ pair p w ∧ Row p c z v w k V := by
  obtain ⟨s,hs,es⟩ := sc
  obtain ⟨x,hx,ex⟩ := pd
  obtain ⟨v,y,lo,hi,⟨hy,w,ev,ey⟩,k,hk⟩ :=
    orbit hp pc hs es z.toNat (by omega) (by omega) ⟨hx,d,ez,ex⟩
  obtain ⟨i,ei⟩ := runMod p c s v y k
  rw [hk] at ei
  have hc := hp.trans pc
  have hw : 0≤w := by
    by_contra! H
    nlinarith [mul_neg_of_pos_of_neg hp H]
  have I : (s*y)^2-(p*v)^2=p*(c+w-p)+1 := by
    rw [mul_pow,mul_pow,ey,ev,es];ring
  have jp : 0<p*v+s*y := by
    have h' : 0<p*(c+w-p) := mul_pos hp (by omega)
    by_contra! H
    linarith only [I,h',mul_nonpos_of_nonneg_of_nonpos
      (show 0≤s*y-p*v by have := mul_pos hs hy;omega) H]
  let V (n : ℕ) := (runP p c s v y n).1
  have hk' : V k=z := congrArg Prod.fst hk
  have E : V 1=v+2*c*(p*v+s*y) := by simp only [V,runP];ring
  refine ⟨v,w,k,V,⟨lo,hi,i,ei⟩,⟨y,hy,ey⟩,
    hp,pc,hw,lo,hi,ev,⟨s,p*v+s*y,hs,es,jp,E,?_,lo,?_,⟨_,E⟩,y,⟨hy,w,ev,ey⟩,rfl⟩,
    rfl,?_,hk',?_⟩
  · linear_combination I
  · linarith only [E,mul_pos hc jp]
  · intro n
    simp only [V,runP]
    linear_combination 4*p*c*(runP p c s v y n).1*es
  · by_contra! H
    have h : k=0 := by omega
    rw [h] at hk'
    change v=z at hk'
    omega

variable {p q c z v w : ℤ} {k l : ℕ} {V W : ℕ → ℤ}

theorem Row.inc (r : Row p c z v w k V) (n : ℕ) :
    V n<V (n+1) ∧ c<V (n+1) ∧ 4*p*c*V (n+1)<V (n+2) := by
  have hp := r.hp
  have hc := hp.trans r.pc
  have H : V n<V (n+1) ∧ c<V (n+1) := by
    induction n with
    | zero =>
      obtain ⟨_,i,_,_,hi,h,_⟩ := r.first
      have lo := r.lo
      have hi' := r.hi
      rw [r.start]
      constructor <;> linarith only [h,lo,hi',mul_le_mul_of_nonneg_left (show 1≤ i by omega) hc.le]
    | succ n ih =>
      have e := r.recu n
      have := show 0<V (n+1) by omega
      constructor <;> linarith only [e,ih.1,ih.2,show 0<p*c*V (n+1) by positivity]
  exact ⟨H.1,H.2,by linarith only [r.recu n,H.1,H.2,hc]⟩

theorem Row.mono (r : Row p c z v w k V) : StrictMono V :=
  strictMono_nat_of_lt_succ fun i => (r.inc i).1

theorem startLt (r : Row p c z v w k V) (s : Row q c z v w l W) (pq : p<q)
    (m : 4*q+4*q^2*w<c) : V 1<W 1 := by
  obtain ⟨_,i,_,_,hi,h,e,_⟩ := r.first
  obtain ⟨_,j,_,_,hj,h',e',_⟩ := s.first
  have hp := r.hp
  have hq := s.hp
  have hw := r.hw
  have hc := hp.trans r.pc
  have pc := s.pc
  have H : c+w-p-q+2*v*i>0 := by
    have m' : 4*q<c := by linarith only [m,show 0≤q^2*w by positivity]
    have A : 4*v^2*(p*q+1)<(c+w-p-q)^2 := by
      have e1 : 4*v^2*(p*q+1)≤4*v^2*q^2 := by
        exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      have e2 : 4*v^2*q^2<(c-2*q)^2 := by
        rw [r.ev];linarith only [mul_lt_mul_of_pos_left m hc]
      exact (e1.trans_lt e2).trans (by apply pow_lt_pow_left₀ <;> omega)
    by_contra! B
    have I : (2*p*v^2+c+w-p-q)^2-(2*v*(i-p*v))^2 =
        (c+w-p-q)^2-4*v^2*(p*q+1) := by linear_combination -4*v^2*e
    have h1 : 0≤2*p*v^2 := by positivity
    have h2 : 2*p*v^2+c+w-p-q≤ -(2*v*(i-p*v)) := by linarith only [B]
    have h3 : (2*p*v^2+c+w-p-q)^2≤(-(2*v*(i-p*v)))^2 := by gcongr;omega
    linarith only [h3,A,I]
  have ij : i<j := by
    have f : (j-i)*(j+i-2*q*v)=(q-p)*(c+w-p-q+2*v*i) := by linear_combination e'-e
    have h1 : 0<j-2*q*v := by
      by_contra! f'
      linarith only [e',mul_nonpos_of_nonneg_of_nonpos hj.le f',
        mul_pos hq (show 0<c+w-q by omega)]
    by_contra! bad
    linarith only [f,mul_pos (sub_pos.mpr pq) H,
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr bad) (show 0≤j+i-2*q*v by omega)]
  linarith only [h,h',mul_lt_mul_of_pos_left ij hc]
end D44

/-! ## Order44 -/

namespace D44
set_option maxHeartbeats 1500000
variable {p q c z v w : ℤ} {k l : ℕ} {V W : ℕ → ℤ}
theorem indexLt (r : Row p c z v w k V) (s : Row q c z v w l W) (pq : p<q)
    (m : 4*q+4*q^2*w<c) : l<k := by
  have hp := r.hp
  have hc := hp.trans r.pc
  have inc (n : ℕ) : V (n+1)<W (n+1) ∧ V n+W (n+1)>W n+V (n+1) := by
    induction n with
    | zero =>
      have h := startLt r s pq m
      rw [r.start,s.start,show (0:ℕ)+1=1 by rfl]
      omega
    | succ i ih =>
      have ht := (r.inc i).2.1
      have A : p*c*V (i+1)<q*c*W (i+1) := by
        have : 0<V (i+1) := hc.trans ht
        exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right pq hc) this |>.trans
          (mul_lt_mul_of_pos_left ih.1 (by have := s.hp;positivity))
      constructor <;> linarith only [r.recu i,s.recu i,ih.1,ih.2,A]
  by_contra! H
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt r.index)
  have := s.mono.monotone H
  have h' : V k<W k := by rw [hn];exact (inc n).1
  linarith only [h',r.last,s.last,this]

theorem threeRows {u a b c d : ℤ} (h : Bad u a b c d) :
    ∃ z v w i j k U A B, z^2=c*d+1 ∧ 4*b+4*b^2*w<c ∧
      Row u c z v w i U ∧ Row a c z v w j A ∧ Row b c z v w k B ∧ k<j ∧ j< i := by
  have HH {w : ℤ} := seedSize (w:=w) h
  obtain ⟨ua,⟨hu,ub,bc,cd,_,uc,ud,bp,bd,z,hz,ez⟩,ha,ab,_,_,_,ac,ad,_⟩ := h
  have hb := hu.trans ub
  have hc := hb.trans bc
  have cz : c<z := by nlinarith [mul_lt_mul_of_pos_left cd hc]
  obtain ⟨v,w,i,U,ru,pu,r⟩ := getRow hu (ub.trans bc) uc ud cz ez
  obtain ⟨v',w',j,A,ra,pa,s⟩ := getRow ha (ab.trans bc) ac ad cz ez
  obtain ⟨v'',w'',k,B,rb,pb,t⟩ := getRow hb bc bp bd cz ez
  obtain ⟨rfl,rfl⟩ := matchRes hc ru ra r.ev s.ev
  obtain ⟨rfl,rfl⟩ := matchRes hc ru rb r.ev t.ev
  have hw := r.hw
  have m : 4*b+4*b^2*w<c := by
    apply HH
    rcases eq_or_lt_of_le hw with H|H
    · exact .inl H.symm
    have wc : w<c := by
      by_contra! n
      linarith only [r.ev,mul_le_mul_of_nonneg_left n hc.le,
        mul_pos (sub_pos.mpr r.hi) (show 0<c+v by have := r.lo;omega)]
    refine .inr ⟨H,wc,pu,pa,pb,|v|,abs_pos.mpr ?_,by rw [sq_abs,r.ev]⟩
    intro ho
    have E := r.ev
    rw [ho] at E
    linarith only [E,mul_pos hc H]
  have l : 4*a+4*a^2*w<c := lt_of_le_of_lt (by gcongr) m
  exact ⟨z,v,w,i,j,k,U,A,B,ez,m,r,s,t,indexLt s t ab m,indexLt r s ua l⟩
end D44

/-! ## Scale44 -/

namespace D44
set_option maxHeartbeats 1700000
variable {p q c z v w : ℤ} {k l : ℕ} {V W : ℕ → ℤ}

theorem firstBound (r : Row p c z v w k V) (s : Row q c z v w l W) :
    W 1≤2*c*V 1 := by
  obtain ⟨a,_,ha,ea,_,_,_,j⟩ := r.first
  obtain ⟨b,_,hb,eb,_,_,_,j'⟩ := s.first
  have hp := r.hp
  have hq := s.hp
  have hc := hp.trans r.pc
  have cv : c<V 1 := (r.inc 0).2.1
  rcases le_or_gt v 0 with H|H
  · have e : W 1≤2*c^2 := le_of_not_gt (fun t => (not_lt.mpr H) (jumpPos hq s.pc hb eb t j'))
    linarith only [e,mul_lt_mul_of_pos_left cv hc]
  · have h1 := stepMax hq s.pc hb eb H j'
    have h2 := (jumpBound hp r.pc ha ea H.le j).1
    linarith only [h1,mul_lt_mul_of_pos_left h2 hc,
      mul_le_mul_of_nonneg_right (show 1≤p by omega) (show 0≤c^2*v by positivity),
      show 0<c^2*v by positivity]

theorem Row.lower (r : Row p c z v w k V) (n : ℕ) : (4*p*c)^n*V 1≤V (n+1) := by
  have hp := r.hp
  have hc := hp.trans r.pc
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_left ih (by positivity)) (r.inc n).2.2.le

theorem Row.upper (r : Row p c z v w k V) (n : ℕ) : V (n+1)≤(6*p*c)^n*V 1 := by
  have hp := r.hp
  have hc := hp.trans r.pc
  induction n with
  | zero => simp
  | succ n ih =>
    have c1 := (r.inc n).2.1
    have h1 : -c<V n := r.lo.trans_le (by rw [← r.start];exact r.mono.monotone (Nat.zero_le n))
    have ep : 3≤2*p*c := by have := r.pc; nlinarith
    rw [pow_succ',mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (by positivity))
    linarith only [r.recu n,c1,h1,
        mul_le_mul_of_nonneg_right ep (show 0≤V (n+1) by omega)]

theorem highIndex (r : Row p c z v w k V) (s : Row q c z v w l W)
    (diff : l+2≤k) : 3≤l := by
  have hp := r.hp
  have hc := hp.trans r.pc
  have hq := s.hp
  have qc := s.pc
  have hk := s.index
  have h1 : c<V 1 := (r.inc 0).2.1
  have vp := hc.trans h1
  have e : W l=V k := s.last.trans r.last.symm
  by_contra! H
  have t (n : ℕ) (hn : l=n+1) : (4*p*c)^(n+2)*V 1≤(6*q*c)^n*(2*c*V 1) := by
    subst l
    calc
      _ ≤ V (n+2+1) := r.lower (n+2)
      _ ≤ V k := r.mono.monotone (by omega)
      _ = W (n+1) := e.symm
      _ ≤ (6*q*c)^n*W 1 := s.upper n
      _ ≤ _ := mul_le_mul_of_nonneg_left (firstBound r s) (by positivity)
  have m : 4*c≤4*p*c := by nlinarith
  rcases (show l=1 ∨ l=2 by omega) with hh|hh
  · have n : (4*c)^2*V 1≤(4*p*c)^2*V 1 := by gcongr
    have t0 := t 0 hh
    norm_num at t0
    linarith only [t0,n,mul_le_mul_of_nonneg_right (show c≤c^2 by nlinarith) vp.le,mul_pos hc vp]
  · have n : (4*c)^3*V 1≤(4*p*c)^3*V 1 := by gcongr
    have t1 := t 1 hh
    norm_num at t1
    linarith only [t1,n,mul_lt_mul_of_pos_right qc (show 0<c^2*V 1 by positivity),
      show 0<c^3*V 1 by positivity]

theorem boundLast {u a b c d : ℤ} (h : Bad u a b c d) : (4*u)^8*c^9<d := by
  have hu := h.2.1.1
  obtain ⟨z,v,w,i,j,k,U,A,B,ez,_,r,_,t,kj,ji⟩ := threeRows h
  have hc := hu.trans r.pc
  have H := highIndex r t (by omega)
  have n : 5≤ i := by omega
  have e : (4*u*c)^4*c<z := calc
    _ < (4*u*c)^4*U 1 := mul_lt_mul_of_pos_left (r.inc 0).2.1 (by positivity)
    _ ≤ U 5 := r.lower 4
    _ ≤ U i := r.mono.monotone n
    _ = z := r.last
  have m : (4*u*c)^4*c+1≤z := by omega
  apply lt_of_mul_lt_mul_left _ hc.le
  linarith only [ez,mul_self_le_mul_self (by positivity) m,show 0<u^4*c^5 by positivity]

theorem uniqueness9 {u a b c d : ℤ} (f : quad u b c d) (g : quad a b c d)
    (hd : d≤(4*min u a)^8*c^9) : u=a := by
  rcases lt_trichotomy u a with H|H|H
  · rw [min_eq_left H.le] at hd
    exact ((boundLast ⟨H,f,g⟩).not_ge hd).elim
  · exact H
  · rw [min_eq_right H.le] at hd
    exact ((boundLast ⟨H,g,f⟩).not_ge hd).elim
end D44

/-! ## Integer44 -/

namespace D44
open D1Bound5
set_option maxHeartbeats 2000000

theorem intNorm (f : ℤ →+* ℂ) {x : ℤ} (hx : 0≤x) : ‖f x‖=(x:ℝ) := by
  have e : f x=(x:ℂ) := by simp
  rw [e,Complex.norm_intCast,abs_of_nonneg (by exact_mod_cast hx)]

theorem intApprox {u a c d z : ℤ}
    (hu : 0<u) (hua : u<a) (hc : 4*a<c) (big : 1000≤u*c)
    (uc : pair u c) (ac : pair a c) (ud : pair u d) (ad : pair a d)
    (hz : 0<z) (ez : z^2=c*d+1) (n : ℕ) (hn : 1≤n) :
    1 < 3 * (c:ℝ) * (42 * (a:ℝ)^3*c)^n / (a*(z:ℝ)) +
      (z:ℝ) / (2 * (bennettTwoResidualRate u a c ((a:ℝ)-u)) ^ n) := by
  obtain ⟨r,_,er⟩ := uc
  obtain ⟨s,_,es⟩ := ac
  obtain ⟨x,_,ex⟩ := ud
  obtain ⟨y,_,ey⟩ := ad
  let f := Int.castRingHom ℂ
  have inj : Function.Injective f := Int.cast_injective
  have nu := intNorm f hu.le
  have na := intNorm f (show 0≤a by omega)
  have nc := intNorm f (show 0≤c by omega)
  have nz := intNorm f hz.le
  have nd : ‖f u - f a‖=(a:ℝ)-u := by
    rw [norm_sub_rev,←map_sub,intNorm f (by omega),Int.cast_sub]
  have h1 : f u≠0 := by simpa [f] using hu.ne'
  have h2 : f a≠0 := by simpa [f] using (show a≠0 by omega)
  have h3 : f c≠0 := by simpa [f] using (show c≠0 by omega)
  have h4 : f z≠0 := by simpa [f] using hz.ne'
  have h5 : f u≠f a := inj.ne hua.ne
  have H : ‖f u‖ ≤ ‖f a‖ := by rw [nu,na];exact_mod_cast hua.le
  have C : 4*‖f a‖≤‖f c‖ := by rw [na,nc];exact_mod_cast hc.le
  have P : 1000≤‖f u‖*‖f c‖ := by rw [nu,nc];exact_mod_cast big
  obtain ⟨i,_,gi⟩ := bennett_exists_integral_root_ratio_bound f u c d z r x
    h1 h3 h4 er ex ez P (by linarith only [H,C])
  obtain ⟨j,_,gj⟩ := bennett_exists_integral_root_ratio_bound f a c d z s y
    h2 h3 h4 es ey ez (P.trans (mul_le_mul_of_nonneg_right H (norm_nonneg _))) C
  obtain ⟨t,ht⟩ := bennettTwoRowForm_exists_ne_zero
    (f u) (f a) (f c) (f z) (f i) (f j) h1 h2 h5 h4 n hn
  obtain ⟨L,hL⟩ := bennettTwoRowForm_lift f u a c z i j h1 h2 h5 n hn t
  have nL : L≠0 := by intro e;exact ht (by rw [←hL,e,map_zero])
  have one : 1≤‖f L‖ := by
    have e : f L=(L:ℂ) := rfl
    rw [e,Complex.norm_intCast,←Int.cast_abs]
    exact_mod_cast (show 1≤|L| by have := abs_pos.mpr nL;omega)
  rw [hL] at one
  have K := one.trans_lt (bennettTwoRowForm_norm_lt _ _ _ _ _ _ h1 h2 h3 h5 h4 H P gi gj n hn t)
  rw [nu,na,nc,nz,nd] at K
  exact K
end D44

/-! ## Rates44 -/

namespace D44
open D1Bound5
set_option maxHeartbeats 2800000
noncomputable section

theorem arith {a b c : ℤ} (ha : 2≤a) (ab : a<b) (C : 16*a^2*b^3≤c) :
    (28*a^2*(a-1)^2)^7≤c^6 ∧ 42*a^3≤c ∧ 252*a^2≤c ∧ 1000≤c := by
  have h : (16:ℤ)*a^2*(a+1)^3≤c := le_trans (by gcongr;omega) C
  have hi : 16*a^5≤c := by
    calc
      _ = 16*a^2*a^3 := by ring
      _ ≤ _ := le_trans (by gcongr; omega) h
  have k : 1000≤c := calc
    _ ≤ 16*2^2*(2+1)^3 := by decide
    _ ≤ _ := le_trans (by gcongr) h
  refine ⟨?_,?_,?_,k⟩
  · rcases lt_or_ge a 32 with m|m
    · refine le_trans ?_ (pow_le_pow_left₀ (by positivity) h 6)
      interval_cases a <;> norm_num
    · calc
        _ ≤ (28*a^2*a^2)^7 := by gcongr <;> omega
        _ = 28^7*a^28 := by ring
        _ ≤ 16^6*a^2*a^28 := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have : (32:ℤ)^2≤a^2 := by gcongr
          linarith only [this]
        _ = (16*a^5)^6 := by ring
        _ ≤ _ := by gcongr
  · linarith only [hi,mul_le_mul_of_nonneg_right (show 4≤a^2 by nlinarith) (show 0≤a^3 by positivity),
      show 0<a^3 by positivity]
  · have L : (3:ℤ)^3≤b^3 := by gcongr;omega
    linarith only [C,mul_le_mul_of_nonneg_left L (sq_nonneg a),sq_nonneg a]

theorem rate {u a c : ℝ} (hu : 1≤u) (ua : u<a) (hc : 1000≤c)
    (C : (28*a^2*(a-1)^2)^7≤c^6) :
    (42*a^3*c)^7*c≤(bennettTwoResidualRate u a c (a-u))^7 := by
  have ha : 1<a := by linarith
  have hp := sub_pos.mpr ha
  have hu' := sub_pos.mpr ua
  let R := bennettTwoResidualRate u a c (a-u)
  let L := 28*a^2*(a-1)^2
  have lp : 0<L := by unfold L;positivity
  have cc : 1000≤u*c := by nlinarith
  have bound : 42*a^3*c*c ≤ R*L := by
    have A : (3/2)*a*c^2≤R*(a-1)^2 := by
      have B : (3/2)*a*c^2≤R*(a-u)^2 := by
        unfold R bennettTwoResidualRate
        field_simp
        have B1 : 24*(u*c)^2≤27*(u*c-1)^2 := by nlinarith [sq_nonneg (u*c-1000)]
        have B2 : u*c^2≤(u*c)^2 := by
          linarith only [mul_le_mul_of_nonneg_right (show u≤u^2 by nlinarith) (sq_nonneg c)]
        nlinarith only [B1,B2]
      have rp : 0<R := by
        unfold R bennettTwoResidualRate
        have : 0<u*c-1 := by linarith
        positivity
      exact B.trans (by gcongr)
    unfold L
    linarith only [mul_le_mul_of_nonneg_left A (sq_nonneg a)]
  have rp : 0<R := pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) bound) lp.le
  apply le_of_mul_le_mul_right _ (show 0<c^6 by positivity)
  calc
    _ = (42*a^3*c*c)^7 := by ring
    _ ≤ (R*L)^7 := by gcongr
    _ = R^7*L^7 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left C (by positivity)

theorem windowBound {a c z H R : ℝ} (ha : 1≤a) (hc : 1000≤c)
    (hz : 0<z) (h1 : 1<H) (h2 : 6*c*H^21≤a*((4*c)^34*c)) (hh : 6*c*H≤a*c^3)
    (r : H^7*c≤R^7) (rp : 0<R)
    (T : ∀ n : ℕ, 1≤n → 1 < 3*c*H^n / (a*z) + z / (2*R^n)) : z<(4*c)^34*c := by
  have hp : 0<H := by linarith
  have cp : 1<c := by linarith
  have Hle : H≤R := by
    apply le_of_pow_le_pow_left₀ (by decide : (7:ℕ)≠0) rp.le
    exact le_trans (le_mul_of_one_le_right (by positivity) cp.le) r
  have R1 := h1.trans_le Hle
  have next (n : ℕ) (hn : 21≤n) : 6*c*H^(n+1)≤a*R^n := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
    have d : H^21*c^3≤R^21 := by
      simpa only [mul_pow,←pow_mul] using pow_le_pow_left₀ (by positivity) r 3
    calc
      _ = 6*c*H*(H^21*H^k) := by ring
      _ ≤ a*c^3*(H^21*R^k) := by gcongr
      _ = a*(H^21*c^3)*R^k := by ring
      _ ≤ a*R^21*R^k := by gcongr
      _ = a*R^(21+k) := by ring
  by_contra! Z
  have every (k : ℕ) : 6*c*H^(21+k)≤a*z := by
    induction k with
    | zero =>
      exact le_trans h2 (mul_le_mul_of_nonneg_left Z (by positivity))
    | succ k ih =>
      have hzR : R^(21+k)<z := by
        by_contra! h
        have x : 3*c*H^(21+k)/(a*z)≤1/2 := by
          rw [div_le_iff₀ (by positivity)];linarith only [ih]
        have y : z/(2*R^(21+k))≤1/2 := by
          rw [div_le_iff₀ (by positivity)];linarith only [h]
        linarith only [x,y,T (21+k) (by omega)]
      exact (next (21+k) (by omega)).trans (mul_le_mul_of_nonneg_left hzR.le (by positivity))
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (a*z) h1
  have l : H^k≤H^(21+k) := pow_le_pow_right₀ h1.le (by omega)
  linarith only [hk,l,every k,le_mul_of_one_le_left (show 0≤H^(21+k) by positivity)
    (show 1≤6*c by linarith)]
end
end D44

/-! ## Cap44 -/

namespace D44
open D1Bound5
set_option maxHeartbeats 2000000
theorem cap {u a b c d z : ℤ} (h : Bad u a b c d) (C : 16*a^2*b^3≤c)
    (hz : 0<z) (ez : z^2=c*d+1) : z<(4*c)^34*c := by
  obtain ⟨ua,⟨hu,_,_,_,_,uc,ud,_⟩,ha,ab,_,_,_,ac,ad,_⟩ := h
  obtain ⟨r,t,j,big⟩ := arith (by omega) ab C
  have f : 16*a^5≤c := by
    calc
      _ = 16*a^2*a^3 := by ring
      _ ≤ _ := le_trans (by gcongr) C
  have H : 4*a<c := by nlinarith
  have U : 1000≤u*c := by nlinarith
  have M := intApprox hu ua H U uc ac ud ad hz ez
  have A : (1:ℝ)≤a := by exact_mod_cast (show (1:ℤ)≤a by omega)
  have B : (1000:ℝ)≤c := by exact_mod_cast big
  have F : 16*(a:ℝ)^5≤c := by exact_mod_cast f
  have J : 252*(a:ℝ)^2≤c := by exact_mod_cast j
  have R := rate (u:=(u:ℝ)) (a:=(a:ℝ))
    (by exact_mod_cast (show (1:ℤ)≤u by omega)) (by exact_mod_cast ua) B (by exact_mod_cast r)
  have h2 : 6*(c:ℝ)*(42*(a:ℝ)^3*c)^21≤a*((4*(c:ℝ))^34*c) := by
    have E : 6*(42:ℝ)^21≤4^34*16^13 := by norm_num
    have G : (a:ℝ)^62≤a^65 := pow_le_pow_right₀ A (by decide)
    calc
      _ = 6*42^21*(a:ℝ)^62*a*c^22 := by ring
      _ ≤ 4^34*16^13*(a:ℝ)^65*a*c^22 := by gcongr
      _ = 4^34*(16*(a:ℝ)^5)^13*a*c^22 := by ring
      _ ≤ 4^34*(c:ℝ)^13*a*c^22 := by gcongr
      _ = _ := by ring
  have H1 : 1<42*(a:ℝ)^3*c := by
    have l : (1:ℝ)≤(a:ℝ)^3 := one_le_pow₀ A
    nlinarith only [B,mul_le_mul_of_nonneg_right l (show 0≤(c:ℝ) by positivity)]
  have L : 6*(c:ℝ)*(42*(a:ℝ)^3*c)≤a*(c:ℝ)^3 := by
    linarith only [mul_le_mul_of_nonneg_right J (show 0≤(a:ℝ)*c^2 by positivity)]
  have D : 0<bennettTwoResidualRate u a c ((a:ℝ)-u) := by
    have k : 1000≤(u:ℝ)*c := by exact_mod_cast U
    exact bennettTwoResidualRate_pos _ _ _ _ (by positivity) (by positivity)
      (sub_pos.mpr (by exact_mod_cast ua)) (by linarith)
  exact_mod_cast windowBound A B (z:=(z:ℝ)) (by positivity) H1 h2 L R D M

theorem indexCap {u a b c d z v w : ℤ} {i : ℕ} {V : ℕ → ℤ} (h : Bad u a b c d)
    (C : 16*a^2*b^3≤c) (ez : z^2=c*d+1) (r : Row u c z v w i V) : i≤34 := by
  have hu := r.hp
  have hc := hu.trans r.pc
  have h1 : c<V 1 := (r.inc 0).2.1
  have hz : 0<z := (hc.trans h1).trans_le ((r.mono.monotone r.index).trans_eq r.last)
  by_contra! n
  have m : 4*c≤4*u*c := by nlinarith
  exact (cap h C hz ez).not_ge (calc
    _ ≤ (4*u*c)^34 * V 1 := by gcongr
    _ ≤ V 35 := r.lower 34
    _ ≤ V i := r.mono.monotone n
    _ = z := r.last)
end D44

/-! ## Size44 -/

namespace D44
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000

def smallList (b : ℤ) : List ℤ := ((List.range b.toNat).filter (fun (n : ℕ) =>
    decide (1<n ∧ ((n:ℤ)^2-1)%b=0))).map fun (n : ℕ) => ((n:ℤ)^2-1)/b

def matchSq (w a : ℤ) := (List.range 100).any fun i => (i:ℤ)^2==w*a+1

def uniqueList (l : List ℤ) := l.all fun x => l.all fun y => x==y

theorem finiteTest : ∀ n : Fin 100,
    (if n.val<8 then uniqueList (smallList n.val) else true) = true ∧
    ((smallList n.val).all fun w =>
    uniqueList ((smallList n.val).filter fun p => matchSq w p))=true := by decide +kernel

theorem smallRoot {u b s : ℤ} (hu : 0<u) (ub : u<b) (hs : 0<s) (e : s^2=u*b+1) :
    1<s ∧ s<b := by
  have hb := hu.trans ub
  have m : s≤b := by nlinarith
  have n : s≠b := by
    intro eq
    subst s
    nlinarith [mul_le_mul_of_nonneg_left (show u+1≤b by omega) hb.le]
  constructor
  · nlinarith
  · omega

theorem memSmall {u b : ℤ} (hu : 0<u) (ub : u<b) (p : pair u b) : u∈smallList b := by
  obtain ⟨s,hs,e⟩ := p
  obtain ⟨lo,hi⟩ := smallRoot hu ub hs e
  apply List.mem_map.mpr
  refine ⟨s.toNat,List.mem_filter.mpr ⟨List.mem_range.mpr (show s.toNat<b.toNat by omega),decide_eq_true ?_⟩,?_⟩
  · rw [Int.toNat_of_nonneg hs.le,show s^2-1=u*b by linarith only [e]]
    exact ⟨by omega,by simp⟩
  · rw [Int.toNat_of_nonneg hs.le,show s^2-1=u*b by linarith only [e]]
    exact Int.mul_ediv_cancel _ (by omega)

theorem smallPair {p w b : ℤ} (hp : 0<p) (pb : p<b) (hw : 0<w) (wb : w<b)
    (hb : b<100) (f : pair p w) : matchSq w p=true := by
  obtain ⟨s,hs,e⟩ := f
  have m : p*w≤99*99 := by gcongr <;> omega
  have n : s<100 := by nlinarith
  exact List.any_eq_true.mpr ⟨s.toNat,List.mem_range.mpr (by omega),
    beq_iff_eq.mpr (by rw [Int.toNat_of_nonneg hs.le,e,mul_comm p])⟩

theorem sizeSmall {u a b c d : ℤ} (h : Bad u a b c d) :
    8≤b ∧ (∀ w, Extra u a b c w → w<b → 100≤b) := by
  obtain ⟨ua,⟨hu,ub,_,_,pu,_⟩,ha,ab,_,_,pa,_⟩ := h
  have x := memSmall hu ub pu
  have y := memSmall ha ab pa
  have key {l : List ℤ} (e : uniqueList l=true) (h : u∈l) (g : a∈l) : False :=
    ua.ne (beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp e _ h) _ g))
  have test (hb : b<100) : (if b.toNat<8 then uniqueList (smallList b) else true)=true ∧
      ((smallList b).all fun w => uniqueList ((smallList b).filter fun p => matchSq w p))=true := by
    simpa only [Int.toNat_of_nonneg (ha.trans ab).le] using
      finiteTest ⟨b.toNat,by omega⟩
  constructor
  · by_contra! l
    have m := (test (by omega)).1
    rw [ite_eq_left (by omega)] at m
    exact key m x y
  · rintro w ⟨hw,_,uw,aw,bw,_⟩ wa
    by_contra! l
    have wb := wa
    apply key (List.all_eq_true.mp (test l).2 w (memSmall hw wb (flip bw)))
    · exact List.mem_filter.mpr ⟨x,smallPair hu ub hw wb l uw⟩
    · exact List.mem_filter.mpr ⟨y,smallPair ha ab hw wb l aw⟩

theorem fourW {w a b : ℤ} (hw : 0<w) (wa : w<a) (ab : a<b)
    (aw : pair a w) (bw : pair b w) (pa : pair a b) : 4*w<b := by
  obtain ⟨r,hr,er⟩ := aw
  obtain ⟨s,hs,es⟩ := pa
  obtain ⟨t,ht,et⟩ := bw
  have ha := hw.trans wa
  have hb := ha.trans ab
  let x := w+a+b+2*a*b*w
  let m := x-2*r*s*t
  have e : b*m+1=(s*t-b*r)^2 := by
    unfold m x
    rw [sub_sq,mul_pow,mul_pow,es,et,er];ring
  have n : 0≤m := by
    by_contra! h
    linarith only [e,sq_nonneg (s*t-b*r),show 1<b by omega,
      mul_le_mul_of_nonneg_left (show m≤ -1 by omega) hb.le]
  have z : m*(x+2*r*s*t) = (b-a-w)^2-4*(a*w+1) := by
    unfold m
    rw [mul_comm,←sq_sub_sq,mul_pow,mul_pow,mul_pow,er,es,et]
    unfold x;ring
  by_contra! H
  have g : 0<x := by unfold x;positivity
  linarith only [z,mul_nonneg n (show 0≤x+2*r*s*t by positivity),
    mul_pos (show 0<2*w-(b-a-w) by omega) (show 0<2*w+(b-a-w) by omega),
    mul_lt_mul_of_pos_right wa hw]
end D44

/-! ## Residue44 -/

namespace D44
set_option maxHeartbeats 1700000
variable {p q c z v w : ℤ} {k l : ℕ} {V W : ℕ → ℤ}

def init ( _r : Row p c z v w k V) (s : ℤ) :=
  0<s ∧ s^2=(p*c+1)*(p*w+1) ∧ V 1=v+2*c*(p*v+s)
theorem hasInit (r : Row p c z v w k V) : ∃ s, init r s := by
  obtain ⟨a,_,ha,ea,_,_,_,j⟩ := r.first
  obtain ⟨y,⟨hy,d,ev,ey⟩,e⟩ := j.line
  have hc := r.hp.trans r.pc
  have dw : d=w := mul_left_cancel₀ hc.ne' (by linarith only [ev,r.ev])
  subst d
  exact ⟨a*y,mul_pos ha hy,by rw [mul_pow,ea,ey],by linarith only [e]⟩

def value (p v s : ℤ) (n : ℕ) := p*v*(n:ℤ)^2+n*s

theorem rowResidue (r : Row p c z v w k V) {s : ℤ} (e : init r s) (n : ℕ) :
    ∃ t : ℤ, V n=v+2*c*value p v s n+4*c^2*t := by
  let F (n : ℕ) := ∃ t : ℤ, V n=v+2*c*value p v s n+4*c^2*t
  have both (i : ℕ) : F i ∧ F (i+1) := by
    induction i with
    | zero =>
      constructor
      · exact ⟨0,by simp [r.start,value]⟩
      · exact ⟨0,by simpa [value] using e.2.2⟩
    | succ i ih =>
      refine ⟨ih.2,?_⟩
      obtain ⟨⟨t,h⟩,⟨t',h'⟩⟩ := ih
      refine ⟨(2+4*p*c)*t'-t+2*p*value p v s (i+1),?_⟩
      rw [r.recu i,h',h]
      unfold value
      push_cast
      ring
  exact (both n).1

theorem sameValue (r : Row p c z v w k V) (s : Row q c z v w l W)
    {x y : ℤ} (e : init r x) (g : init s y)
    (a : value p v x k-value q v y l<2*c)
    (b : value q v y l-value p v x k<2*c) :
    value p v x k=value q v y l := by
  obtain ⟨i,hi⟩ := rowResidue r e k
  obtain ⟨j,hj⟩ := rowResidue s g l
  have hc := r.hp.trans r.pc
  have h : value p v x k-value q v y l=2*c*(j-i) := by
    apply mul_left_cancel₀ (show 2*c≠0 by omega)
    linear_combination hj-hi+r.last-s.last
  rcases lt_trichotomy (j-i) 0 with H|H|H
  · linarith only [h,b,mul_le_mul_of_nonneg_left (show j-i≤ -1 by omega) hc.le]
  · rw [H,mul_zero] at h;omega
  · linarith only [h,a,mul_le_mul_of_nonneg_left (show 1≤j-i by omega) hc.le]

theorem pureBound {a : ℤ} (r : Row p c z v w k V)
    (pa : p≤a) (C : 8192*a^2≤c) (w0 : w=0) (K : k≤34)
    {s : ℤ} (e : init r s) :
    s^2=p*c+1 ∧ 5*(k:ℤ)*s<2*c ∧ 0<value p v s k ∧ value p v s k<c := by
  have E := e.2.1
  rw [w0,mul_zero,zero_add,mul_one] at E
  have hp := r.hp
  have hc := hp.trans r.pc
  have hs := e.1
  have h : 0<(k:ℤ) := by have := r.index;omega
  have m : 5*(k:ℤ)*s<2*c := by
    have A : a≤a^2 := by nlinarith
    have F : 8192*p≤c := by linarith only [C,A,pa]
    have G : 8192≤c := by omega
    have k2 : (k:ℤ)^2≤34^2 := by gcongr;omega
    by_contra! H
    linarith only [mul_le_mul_of_nonneg_right F hc.le,E,
      mul_nonneg (sub_nonneg.mpr H) (show 0≤5*(k:ℤ)*s+2*c by positivity),
      mul_le_mul_of_nonneg_right k2 (sq_nonneg s),G,mul_pos hp hc,
      show 8192≤p*c by nlinarith]
  have kp : p*k<s := by
    have : 8192*p≤c := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left (show (k:ℤ)≤34 by omega) hp.le,
      mul_le_mul_of_nonneg_left this hp.le]
  have G := r.ev
  rw [w0,mul_zero,zero_add] at G
  have sign : v=1 ∨ v= -1 := by simpa using G
  refine ⟨E,m,?_⟩
  unfold value
  rcases sign with rfl|rfl <;> constructor <;>
    linarith only [hc,m,mul_lt_mul_of_pos_left kp h,mul_pos h hs,show 0<p*(k:ℤ)^2 by positivity]

theorem pureImpossible (r : Row p c z v w k V) (s : Row q c z v w l W)
    (pq : p<q) (C : 8192*q^2≤c) (w0 : w=0) (K : k≤34) (lk : l<k) : False := by
  obtain ⟨x,f⟩ := hasInit r
  obtain ⟨y,g⟩ := hasInit s
  obtain ⟨ex,hx,px,bx⟩ := pureBound r pq.le C w0 K f
  obtain ⟨ey,hy,py,by'⟩ := pureBound s le_rfl C w0 (by omega) g
  have eq := sameValue r s f g (by omega) (by omega)
  have hq := s.hp
  have hc : 8192≤c := by nlinarith
  have x0 := f.1
  have y0 := g.1
  let D := p*(k:ℤ)^2-q*(l:ℤ)^2
  have I : D*(c+v*(k*x+l*y))=(l:ℤ)^2-(k:ℤ)^2 := by
    unfold D
    unfold value at eq
    linear_combination ((k:ℤ)*x+(l:ℤ)*y)*eq - (k:ℤ)^2*ex+(l:ℤ)^2*ey
  have J : 1156<c+v*(k*x+l*y) := by
    have G := r.ev
    rw [w0,mul_zero,zero_add] at G
    rcases (show v=1 ∨ v= -1 by simpa using G) with rfl|rfl <;>
      linarith only [hx,hy,hc,mul_nonneg (Int.natCast_nonneg k) x0.le,mul_nonneg (Int.natCast_nonneg l) y0.le]
  have m : (l:ℤ)^2<(k:ℤ)^2 := by gcongr
  have n : (k:ℤ)^2≤34^2 := by gcongr;omega
  rcases lt_or_ge D 0 with h|h
  · linarith only [I,J,n,sq_nonneg (l:ℤ),
      mul_le_mul_of_nonneg_right (show D≤ -1 by omega) (show 0≤c+v*(k*x+l*y) by omega)]
  · linarith only [I,m,mul_nonneg h (show 0≤c+v*(k*x+l*y) by omega)]
end D44

/-! ## Compare44 -/

namespace D44
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
variable {p q c z v w : ℤ} {k l : ℕ} {V W : ℕ → ℤ}

theorem firstRatio (r : Row p c z v w k V) (s : Row q c z v w l W) (pq : p<q) :
    W 1≤2*q*V 1 := by
  have hp := r.hp
  have hq := s.hp
  have hc := hp.trans r.pc
  have hw := r.hw
  have qc := s.pc
  obtain ⟨_,x,_,_,hx,ex,m,_⟩ := r.first
  obtain ⟨_,y,_,_,hy,ey,n,_⟩ := s.first
  have H : c+w-p≤x^2-2*v*x := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [m,mul_nonneg (show 0≤p-1 by omega) (sq_nonneg x)]
  have Q : y≤q*x := by
    by_contra! h
    have Y : 0<y-2*q*v := by
      by_contra! h'
      linarith only [n,mul_nonpos_of_nonneg_of_nonpos hy.le h',
        mul_pos hq (show 0<c+w-q by omega)]
    have G : q*(c+w-q)+1≤q^2*(c+w-p) := by
      linarith only [mul_le_mul_of_nonneg_right (show q≤q^2 by nlinarith)
        (show 0≤c+w-p by omega),mul_le_mul_of_nonneg_left (show p+1≤q by omega) hq.le,hq]
    linarith only [mul_pos (sub_pos.mpr h) (show 0<y+q*x-2*q*v by have := mul_pos hq hx;omega),
      mul_le_mul_of_nonneg_left H (sq_nonneg q),n,G]
  have Cv : c<V 1 := (r.inc 0).2.1
  linarith only [mul_le_mul_of_nonneg_left Q hc.le,ey,congrArg (fun t : ℤ=>q*t) ex,
     mul_nonneg (show 0≤q-1 by omega) (show 0≤v+V 1 by have := r.lo;omega),Cv,hc]

theorem upRow (r : Row p c z v w k V) (C : 30≤c) (n : ℕ) :
    10^n*V (n+1)≤(41*p*c)^n*V 1 := by
  have hp := r.hp
  have hc := hp.trans r.pc
  induction n with
  | zero => simp
  | succ n ih =>
    have c1 := (r.inc n).2.1
    have h1 : -c<V n := r.lo.trans_le (by rw [← r.start];exact r.mono.monotone (Nat.zero_le n))
    have H : 10*V (n+2)≤41*p*c*V (n+1) := by
      linarith only [r.recu n,h1,c1,mul_le_mul_of_nonneg_right (show 30≤p*c by nlinarith)
        (show 0≤V (n+1) by omega)]
    rw [pow_succ 10, mul_assoc, pow_succ' (41*p*c),mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_left H (by positivity))
      ((mul_left_comm _ _ _).le.trans (mul_le_mul_of_nonneg_left ih (by positivity)))

theorem ratioTable : ∀ i j : Fin 35, 4≤j.val → j.val< i.val →
    (41*(i.val:ℤ)*(i.val+2))^(j.val-1) <
       2000^(i.val-j.val) * (40*(j.val:ℤ)*(j.val-2))^(j.val-1) := by decide +kernel

theorem growthRatio (r : Row p c z v w k V) (s : Row q c z v w l W)
    (pq : p<q) (C : 8192*q^2≤c) (K : k≤34) (J : 4≤l) (lk : l<k) :
    p*(k:ℤ)*(k+2) < q*(l:ℤ)*(l-2) := by
  have hp := r.hp
  have hq := s.hp
  have hc := hp.trans r.pc
  have h1 : c<V 1 := (r.inc 0).2.1
  have vp := hc.trans h1
  by_contra! B
  let m := l-1
  let e := k-l
  have E : 0<e := by unfold e;omega
  have kl : m+e+1=k := by unfold m e;omega
  have ll : m+1=l := by unfold m;omega
  have R : (41*(k:ℤ)*(k+2))^m < 2000^e * (40*(l:ℤ)*(l-2))^m :=
    ratioTable ⟨k,by omega⟩ ⟨l,by omega⟩ J lk
  have L : 0<(l:ℤ)-2 := by omega
  have A : (41*q*c)^m < 2000^e * (40*p*c)^m := by
    apply lt_of_mul_lt_mul_right _ (show 0≤((l:ℤ)*(l-2))^m by positivity)
    rw [←mul_pow, mul_assoc (2000^e), ←mul_pow]
    calc
      _ ≤ (p*c*(41*(k:ℤ)*(k+2)))^m := by
        apply pow_le_pow_left₀ (by positivity)
        linarith only [mul_le_mul_of_nonneg_left B hc.le]
      _ = (p*c)^m*(41*(k:ℤ)*(k+2))^m := by rw [mul_pow]
      _ < (p*c)^m*(2000^e*(40*(l:ℤ)*(l-2))^m) := mul_lt_mul_of_pos_left R (by positivity)
      _ = _ := by rw [mul_left_comm,←mul_pow];congr 2;ring
  have F : 2*q*2000^e ≤ (4*p*c)^e := calc
    _ ≤ (2*q)^e*2000^e := by
      gcongr
      exact le_self_pow₀ (by omega) E.ne'
    _ = (2*q*2000)^e := by rw [←mul_pow]
    _ ≤ _ := by apply pow_le_pow_left₀ (by positivity);nlinarith [show q≤q^2 by nlinarith]
  have U : (4*p*c)^(m+e)*V 1≤W (m+1) := by
    rw [ll,s.last,←r.last,←kl] -- avoid changing the exponents
    exact r.lower (m+e)
  have T := (mul_le_mul_of_nonneg_left U (show (0:ℤ)≤10^m by positivity)).trans
    ((upRow s (by nlinarith) m).trans (mul_le_mul_of_nonneg_left (firstRatio r s pq) (by positivity)))
  have Y : (41*q*c)^m*(2*q*V 1)<10^m*((4*p*c)^(m+e)*V 1) := calc
    _ < 2000^e*(40*p*c)^m*(2*q*V 1) := mul_lt_mul_of_pos_right A (by positivity)
    _ = (2*q*2000^e)*(40*p*c)^m*V 1 := by ring
    _ ≤ (4*p*c)^e*(40*p*c)^m*V 1 := by gcongr
    _ = _ := by rw [pow_add,show 40*p*c=10*(4*p*c) by ring,mul_pow 10];ring
  exact Y.not_ge T
end D44

/-! ## Value44 -/

namespace D44
set_option maxHeartbeats 1500000
variable {p q c z v w : ℤ} {k l : ℕ} {V W : ℕ → ℤ}

theorem boundV {a b : ℤ} (c0 : 100≤b) (ab : 0<a) (bc : b<c)
    (C : 16*a^2*b^3≤c) (wb : 4*w<b) (ev : v^2=c*w+1) :
    1224*a*|v|<2*c := by
  have hb : 0<b := by omega
  have hc := hb.trans bc
  have v2 : 3*v^2≤b*c := by
    by_cases h : 0≤w
    · linarith only [ev,mul_le_mul_of_nonneg_left (show 3*w+1≤b by omega) hc.le,hc,c0,bc]
    · linarith only [ev,mul_neg_of_pos_of_neg hc (show w<0 by omega),sq_nonneg v,hc,c0,bc,
       mul_le_mul_of_nonneg_left (show w≤ -1 by omega) hc.le]
  have C' : 160000*a^2*b≤c := by
    linarith only [C,mul_le_mul_of_nonneg_left (show 10000≤b^2 by nlinarith) (show 0≤a^2*b by positivity)]
  by_contra! H
  have P := mul_self_le_mul_self (show 0≤2*c by positivity) H
  rw [←sq,←sq,mul_pow (1224*a),sq_abs] at P
  linarith only [P,mul_le_mul_of_nonneg_left v2 (sq_nonneg a),
    mul_le_mul_of_nonneg_right C' hc.le,show 0<a^2*b*c by positivity]

theorem valueBound (r : Row p c z v w k V) {x e m : ℤ} (f : init r x)
    (wh : 0<w) (em : e=1 ∨ e= -1) (ev : v=e*m) (mp : 0<m)
    (K : 4≤k) (k' : k≤34) :
    0≤e*value p v x k ∧
    p*(k:ℤ)*(k-2)*m≤e*value p v x k ∧
    e*value p v x k≤p*(k:ℤ)*(k+2)*m ∧ e*value p v x k≤1224*p*m := by
  have hc := r.hp.trans r.pc
  have hp := r.hp
  have mv : m^2=c*w+1 := by
    have h := r.ev
    rw [ev] at h
    rcases em with rfl|rfl <;> simpa using h
  have hx := f.1
  have hi : x≤2*p*m := by
    have x2 : x^2≤(2*p*c)*(2*p*w) := calc
      _ = _ := f.2.1
      _ ≤ _ := by gcongr <;> nlinarith
    by_contra! H
    have M : (2*p*m)^2<x^2 := by gcongr
    rw [mul_pow,mv] at M
    linarith only [M,x2,sq_nonneg p]
  have m1 := mul_le_mul_of_nonneg_left hi (Int.natCast_nonneg k)
  have m2 := mul_nonneg (Int.natCast_nonneg k) hx.le
  have b : p*(k:ℤ)*(k-2)*m≤e*value p v x k ∧ e*value p v x k≤p*(k:ℤ)*(k+2)*m := by
    unfold value
    rw [ev]
    rcases em with rfl|rfl <;> constructor <;> linarith only [m1,m2]
  have L : 0≤(k:ℤ)-2 := by omega
  have A : (k:ℤ)*(k+2)≤34*36 := by gcongr <;> omega
  exact ⟨le_trans (by positivity) b.1,b.1,b.2,le_trans b.2 (by
    linarith only [mul_le_mul_of_nonneg_left A (show 0≤p*m by positivity)])⟩

theorem nonzeroImpossible (r : Row p c z v w k V) (s : Row q c z v w l W)
    (pq : p<q) (C : 8192*q^2≤c) (K : k≤34) (J : 4≤l) (lk : l<k)
    (wh : 0<w) (M : 1224*q*|v|<2*c) : False := by
  obtain ⟨x,f⟩ := hasInit r
  obtain ⟨y,g⟩ := hasInit s
  have hc := r.hp.trans r.pc
  have vp : v≠0 := by intro h;have := r.ev;rw [h] at this;nlinarith
  have mp := abs_pos.mpr vp
  obtain ⟨e,em,ev⟩ : ∃ e : ℤ,(e=1 ∨ e= -1) ∧ v=e*|v| := by
    rcases le_total 0 v with h|h
    · exact ⟨1,.inl rfl,by rw [abs_of_nonneg h,one_mul]⟩
    · exact ⟨-1,.inr rfl,by rw [abs_of_nonpos h];ring⟩
  obtain ⟨a,_,b,d⟩ := valueBound r f wh em ev mp (by omega) K
  obtain ⟨i,j,_,t⟩ := valueBound s g wh em ev mp J (by omega)
  have L : 1224*p*|v|<2*c := lt_trans (by gcongr) M
  have eq : value p v x k=value q v y l := by
    apply sameValue r s f g
    all_goals rcases em with rfl|rfl <;> linarith only [a,d,i,t,M,L]
  rw [eq] at b
  exact (mul_lt_mul_of_pos_right (growthRatio r s pq C K J lk) mp).not_ge (j.trans b)
end D44

/-! ## Extra44 -/

namespace D44
set_option maxHeartbeats 1500000

theorem highReg {u a b c : ℤ} (hu : 0<u) (ua : u<a) (ab : a<b) (bc : b<c)
    (g : Reg u a b c) : 4*a*b<c := by
  have ha := hu.trans ua
  have hb := ha.trans ab
  have hc := hb.trans bc
  have e : 4*(u*a+1)*b*c < (b+c)^2 := by
    unfold Reg at g
    linarith only [g,mul_pos (show 0<u+a by omega) (show 0<2*b+2*c-u-a by omega),
      mul_pos hu ha]
  have k : 4*b*(u*a+1)<3*b+c := by
    apply lt_of_mul_lt_mul_right _ hc.le
    linarith only [e,mul_lt_mul_of_pos_left bc hb]
  linarith only [k,hb,mul_le_mul_of_nonneg_right (show 1≤u by omega) (show 0≤a*b by positivity)]

theorem highFour {u a b c : ℤ} (hu : 0<u) (ua : u<a) (ab : a<b) (bc : b<c)
    (ub : pair u b) (uc : pair u c) (pa : pair a b) (ac : pair a c) (t : pair b c) :
    4*a*b<c := by
  rcases lt_or_ge c (4*b^3) with H|H
  · exact highReg hu ua ab bc (modest hu ua ab bc ub uc pa ac t H).2
  have hb := (hu.trans ua).trans ab
  linarith only [H,mul_lt_mul_of_pos_right (show a<b^2 by nlinarith) hb]

theorem vBound {u a b c d v w : ℤ} (h : Bad u a b c d) (C : 16*a^2*b^3≤c)
    (f : Extra u a b c w) (ev : v^2=c*w+1) : 1224*a*|v|<2*c := by
  have B := sizeSmall h
  have big := B.1
  obtain ⟨ua,⟨hu,ub,bc,_,pu,uc,_,t,_⟩,ha,ab,_,_,pa,ac,_⟩ := h
  have hb := ha.trans ab
  have hc := hb.trans bc
  rcases lt_or_gt_of_ne (different hb f.2.2.2.2.1) with L|L
  · obtain ⟨hw,wc,uw,aw,bw,cw⟩ := f
    have W := highFour hu ua ab L pu uw pa aw bw
    have D := wideLast (show Bad u a b w c from
      ⟨ua,⟨hu,ub,L,wc,pu,uw,uc,bw,t,flip cw⟩,ha,ab,L,wc,pa,aw,ac,bw,t,flip cw⟩)
    have Z : 1000000*a^2*w≤c := by
      have V : (4*a*b)^2≤w^2 := by gcongr
      have F : (8:ℤ)^4≤b^4 := by gcongr
      linarith only [D,mul_le_mul_of_nonneg_right V (show 0≤b^2*w by positivity),
        mul_le_mul_of_nonneg_right F (show 0≤a^2*w by positivity),show 0<a^2*w by positivity]
    by_contra! H
    have P := mul_self_le_mul_self (show 0≤2*c by positivity) H
    rw [←sq,←sq,mul_pow (1224*a),sq_abs,ev] at P
    linarith only [P,mul_le_mul_of_nonneg_right Z hc.le,show 0<a^2*c*w by positivity,
      mul_le_mul_of_nonneg_left (show 1≤c*w by nlinarith) (sq_nonneg a)]
  · have m := B.2 w f L
    obtain ⟨hw,_,uw,aw,bw,_⟩ := f
    have W : 4*w<b := by
      rcases lt_or_gt_of_ne (different ha aw) with M|M
      · have N := highFour hu ua M L uw pu aw pa (flip bw)
        linarith only [N,mul_le_mul_of_nonneg_right (show 1≤a by omega) hw.le]
      · exact fourW hw M ab aw bw pa
    exact boundV m ha bc C W ev

theorem Row.pairFirst {p c z v w : ℤ} {k : ℕ} {V : ℕ → ℤ} (r : Row p c z v w k V) : pair p w := by
  obtain ⟨_,_,_,_,_,_,_,j⟩ := r.first
  obtain ⟨y,⟨hy,d,ev,ey⟩,_⟩ := j.line
  have hc := r.hp.trans r.pc
  have dw : d=w := mul_left_cancel₀ hc.ne' (by linarith only [ev,r.ev])
  exact ⟨y,hy,by rw [←dw,ey]⟩
end D44

/-! ## Main44 -/

namespace D44
set_option maxHeartbeats 2500000
theorem excludeLarge {u a b c d : ℤ} (h : Bad u a b c d)
    (C : 16*a^2*b^3≤c) : False := by
  have B := (sizeSmall h).1
  have ua := h.1
  obtain ⟨z,v,w,i,j,k,U,A,T,ez,_,r,s,t,kj,ji⟩ := threeRows h
  have K := indexCap h C ez r
  have L := highIndex r t (by omega)
  have N : 8192*a^2≤c := by
    have m : (8:ℤ)^3≤b^3 := by gcongr
    linarith only [C,mul_le_mul_of_nonneg_left m (sq_nonneg a)]
  rcases eq_or_lt_of_le r.hw with H|H
  · exact pureImpossible r s ua N H.symm K ji
  have hc := r.hp.trans r.pc
  have wc : w<c := by
    by_contra! n
    linarith only [r.ev,mul_le_mul_of_nonneg_left n hc.le,
      mul_pos (sub_pos.mpr r.hi) (show 0<c+v by have := r.lo;omega)]
  have pv : v≠0 := by intro e;have := r.ev;rw [e] at this;nlinarith
  have E : Extra u a b c w := ⟨H,wc,r.pairFirst,s.pairFirst,t.pairFirst,|v|,
    abs_pos.mpr pv,by rw [sq_abs,r.ev]⟩
  exact nonzeroImpossible r s ua N K (by omega) ji H (vBound h C E r.ev)

/-- The missing edge is forced, as is regularity of the four smallest entries. -/
theorem forcePair {u a b c d : ℤ} (h : Bad u a b c d) :
    pair u a ∧ Reg u a b c ∧ c<4*b^3 ∧ ZeroOrbit u a b c d ∧ (4*u)^8*c^9<d := by
  rcases smallOrBig h with ⟨_,L,P,R⟩ | C
  · exact ⟨P,R,L,pureSmall h.1 h.2.1 h.2.2 L,boundLast h⟩
  · exact (excludeLarge h C).elim

/-- Nine given edges of an ordered quintuple force the tenth, without outside hypotheses. -/
theorem missingEdge {u a b c d : ℤ} (f : quad u b c d) (g : quad a b c d) :
    u=a ∨ pair u a := by
  rcases lt_trichotomy u a with h|h|h
  · exact Or.inr (forcePair ⟨h,f,g⟩).1
  · exact Or.inl h
  · exact Or.inr (flip (forcePair ⟨h,g,f⟩).1)

def Quintuple (u a b c d : ℤ) : Prop :=
  0<u ∧ u<a ∧ a<b ∧ b<c ∧ c<d ∧
  pair u a ∧ pair u b ∧ pair u c ∧ pair u d ∧
  pair a b ∧ pair a c ∧ pair a d ∧ pair b c ∧ pair b d ∧ pair c d

def NoFive := ∀ u a b c d, ¬ Quintuple u a b c d

theorem toFive {u a b c d : ℤ} (h : Bad u a b c d) : Quintuple u a b c d := by
  have P := (forcePair h).1
  obtain ⟨ua,⟨hu,_,bc,cd,ub,uc,ud,ps⟩,_,ab,_,_,pa,ac,ad,_⟩ := h
  exact ⟨hu,ua,ab,bc,cd,P,ub,uc,ud,pa,ac,ad,ps⟩

theorem ofFive {u a b c d : ℤ} (h : Quintuple u a b c d) : Bad u a b c d := by
  obtain ⟨hu,ua,ab,bc,cd,_,ub,uc,ud,pa,ac,ad,ps⟩ := h
  exact ⟨ua,⟨hu,ua.trans ab,bc,cd,ub,uc,ud,ps⟩,hu.trans ua,ab,bc,cd,pa,ac,ad,ps⟩

theorem equivalence : Problem44 ↔ NoFive := by
  constructor
  · intro h u a b c d H
    obtain ⟨ua,f,g⟩ := ofFive H
    exact ua.ne (h u a b c d f g)
  · intro h u a b c d f g
    rcases lt_trichotomy u a with H|H|H
    · exact (h u a b c d (toFive ⟨H,f,g⟩)).elim
    · exact H
    · exact (h a u b c d (toFive ⟨H,g,f⟩)).elim

end D44
