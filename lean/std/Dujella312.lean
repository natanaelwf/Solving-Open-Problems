import Std

/- Dujella 3.12. Construction by Natanael Wildner Fraga. Lean 4.24.0. See Sext.problem_3_12 and Sext.infinite_pairs. -/

/- Seeds -/

namespace Sext

def a : Rat := -526592 / 345^2
def b : Rat := -12167 / 132^2
def c : Rat := 839673 / 2530^2
def q : Rat := a*b*c
def A : Rat := a*b+a*c+b*c
def B : Rat := q*(a+b+c)
def C : Rat := q^2
def s : Rat := 3596280961 / 2880405000
def m : Rat := 91/45 - 8567/13225 + 4613/4840
def K : Rat := 13274772742440000
def f (x : Rat) := x^3+A*x^2+B*x+C
def fp (x : Rat) := 3*x^2+2*A*x+B

theorem qnz : q ≠ 0 := by decide +kernel
theorem snz : s ≠ 0 := by decide +kernel
theorem knz : K ≠ 0 := by decide +kernel
theorem atS : f 1 = s^2 := by decide +kernel
theorem inflect : m^2 = A+3 := by decide +kernel
theorem deriv : fp 1 = 2*s*m := by decide +kernel
theorem constEq : (m-s)^2 = 1+q^2 := by decide +kernel

def Sq (x : Rat) : Prop := ∃ r : Rat, x = r^2
def Pair (x y : Rat) := Sq (x*y+1)
def SquareDen (z : Rat) : Prop := ∃ n : Nat, z.den = n^2

theorem Pair.symm {x y : Rat} (h : Pair x y) : Pair y x := by
  unfold Pair; rw [Rat.mul_comm]; exact h

theorem pairAB : Pair a b := ⟨91/45,by decide +kernel⟩
theorem pairAC : Pair a c := ⟨8567/13225,by decide +kernel⟩
theorem pairBC : Pair b c := ⟨4613/4840,by decide +kernel⟩

theorem basicDen : SquareDen a ∧ SquareDen b ∧ SquareDen c :=
  ⟨⟨345,by decide +kernel⟩,⟨132,by decide +kernel⟩,⟨2530,by decide +kernel⟩⟩

theorem cancel {x y t : Rat} (ht : t ≠ 0) (h : x*t = y*t) : x=y := by grind
theorem sq_cancel {x y : Rat} (hy : y ≠ 0) (h : Sq (x*y^2)) : Sq x := by
  obtain ⟨r,hr⟩ := h
  have he := Rat.div_mul_cancel (a := r) hy
  exact ⟨r/y, by grind⟩

end Sext

/- Denominator -/
namespace Sext

private def Clears (d : Nat) (x : Rat) := ∃ n : Int, x*d = (n : Rat)

private theorem clearsSelf (x : Rat) : Clears x.den x := by
  refine ⟨x.num, ?_⟩
  have h := Rat.mkRat_self x
  rw [Rat.mkRat_eq_div] at h
  have he := Rat.div_mul_cancel (a := (x.num : Rat)) (show (x.den : Rat) ≠ 0 by simp [x.den_nz])
  rw [h] at he; exact he

private theorem clearsDvd {d : Nat} {x : Rat} (hd : d ≠ 0) (h : Clears d x) : x.den ∣ d := by
  obtain ⟨n, hn⟩ := h
  have nd : (d : Rat) ≠ 0 := by simp [hd]
  have he : x = mkRat n d := by
    rw [Rat.mkRat_eq_div]
    exact cancel nd (hn.trans (Rat.div_mul_cancel nd).symm)
  rw [he, Rat.den_mkRat, if_neg hd]
  exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_left ..)

private theorem dvdClears {d : Nat} {x : Rat} (h : x.den ∣ d) : Clears d x := by
  obtain ⟨k,rfl⟩ := h
  obtain ⟨n,hn⟩ := clearsSelf x
  exact ⟨n*k, by simp only [Rat.natCast_mul,Rat.intCast_mul,Rat.intCast_natCast]; grind⟩

private theorem den_sub (x : Rat) (n : Int) : ((n : Rat)-x).den = x.den := by
  have h : ∀ y : Rat, ((n : Rat)-y).den ∣ y.den := by
    intro y
    obtain ⟨k,hk⟩ := clearsSelf y
    apply clearsDvd y.den_nz
    exact ⟨n*y.den-k, by simp only [Rat.intCast_sub,Rat.intCast_mul,Rat.intCast_natCast]; grind⟩
  have t := h (n-x)
  rw [show (n : Rat)-(n-x) = x by grind] at t
  exact Nat.dvd_antisymm (h x) t

private theorem den_mul (x : Rat) (n : Int) : ((n : Rat)*x).den ∣ x.den := by
  apply clearsDvd x.den_nz
  obtain ⟨k,hk⟩ := clearsSelf x
  exact ⟨n*k,by rw [Rat.intCast_mul]; grind⟩

private theorem square_part (z t : Rat) (n k : Int) (h : (k : Rat)*z = (n : Rat) - t^2) :
    SquareDen ((k : Rat)*z) := by
  exact ⟨t.den,by rw [h, den_sub, Rat.den_pow]⟩

/-- Bézout identity and least common multiple of the reduced denominators. -/
theorem denominator {z : Rat} (ha : Pair a z) (hb : Pair b z) : SquareDen z := by
  obtain ⟨r,hr⟩ := ha
  obtain ⟨t,ht⟩ := hb
  have ea : (119025 : Rat)*a = -526592 := by decide +kernel
  have eb : (17424 : Rat)*b = -12167 := by decide +kernel
  let x := (526592 : Rat)*z
  let y := (12167 : Rat)*z
  have sx : SquareDen x := square_part z (345*r) 119025 526592 (by
    simp only [Rat.intCast_ofNat]; grind)
  have sy : SquareDen y := square_part z (132*t) 17424 12167 (by
    simp only [Rat.intCast_ofNat]; grind)
  let d := Nat.lcm x.den y.den
  have he : z.den = d := by
    apply Nat.dvd_antisymm
    · apply clearsDvd (Nat.lcm_ne_zero x.den_nz y.den_nz)
      obtain ⟨u,hu⟩ := dvdClears (x := x) (d := d) (Nat.dvd_lcm_left ..)
      obtain ⟨v,hv⟩ := dvdClears (x := y) (d := d) (Nat.dvd_lcm_right ..)
      refine ⟨223543*v - 5165*u, ?_⟩
      simp only [Rat.intCast_sub,Rat.intCast_mul,Rat.intCast_ofNat]
      unfold x at hu; unfold y at hv
      grind
    · exact Nat.lcm_dvd (den_mul z 526592) (den_mul z 12167)
  obtain ⟨u,hu⟩ := sx
  obtain ⟨v,hv⟩ := sy
  exact ⟨Nat.lcm u v,by rw [he]; unfold d; rw [hu,hv,Nat.pow_lcm_pow]⟩
end Sext

/- Avoid -/
namespace Sext

def Almost (P : Rat → Prop) := ∃ l : List Rat, ∀ x, x ∉ l → P x
def Many (P : Rat → Prop) := ∀ l : List Rat, ∃ x, P x ∧ x ∉ l

theorem Almost.and {P Q : Rat → Prop} (h : Almost P) (k : Almost Q) :
    Almost (fun x => P x ∧ Q x) := by
  obtain ⟨l,hl⟩ := h
  obtain ⟨r,hr⟩ := k
  exact ⟨l++r,fun x hx => ⟨hl x (fun t => hx (List.mem_append.mpr (.inl t))),
    hr x (fun t => hx (List.mem_append.mpr (.inr t)))⟩⟩

theorem Almost.all (l : List Rat) {P : Rat → Rat → Prop}
    (h : ∀ y, Almost (P y)) : Almost (fun x => ∀ y ∈ l, P y x) := by
  induction l with
  | nil => exact ⟨[],by simp⟩
  | cons a l ih => simpa only [List.forall_mem_cons] using ((h a).and ih)

theorem Almost.out (l : List Rat) : Almost (fun x => x ∉ l) := ⟨l,fun _ h => h⟩

theorem Many.get {P Q : Rat → Prop} (h : Many P) (k : Almost Q) :
    ∃ x, P x ∧ Q x := by
  obtain ⟨l,hl⟩ := k
  obtain ⟨x,hx,hn⟩ := h l
  exact ⟨x,hx,hl _ hn⟩

inductive Horner : Nat → (Rat → Rat) → Prop
  | const (c : Rat) : Horner 0 (fun _ => c)
  | step {n : Nat} {f : Rat → Rat} (a : Rat) (h : Horner n f) :
      Horner (n+1) (fun x => a + x * f x)

section
variable {f g : Rat → Rat} {n m : Nat}
theorem Horner.diff (h : Horner (n+1) f) (r : Rat) :
    ∃ d, Horner n d ∧ ∀ x, f x - f r = (x-r) * d x := by
  induction n generalizing f with
  | zero =>
    cases h with
    | step a h =>
      cases h with
      | const b => exact ⟨_, .const b, fun x => by grind⟩
  | succ n ih =>
    cases h with
    | @step _ g a h =>
      obtain ⟨d,hd,he⟩ := ih h
      refine ⟨_, .step (g r) hd, fun x => ?_⟩
      have := he x
      grind

theorem Horner.few (h : Horner n f) (h0 : ¬ ∀ x, f x = 0) :
    Almost (fun x => f x ≠ 0) := by
  induction n generalizing f with
  | zero =>
    cases h with
    | const c => exact ⟨[],fun _ _ e => h0 (fun _ => e)⟩
  | succ n ih =>
    by_cases hr : ∃ r, f r = 0
    · obtain ⟨r,hr⟩ := hr
      obtain ⟨d,hd,he⟩ := h.diff r
      have hdz : ¬ ∀ x, d x = 0 := by
        intro hbad
        apply h0
        intro x
        have := he x
        rw [hbad x,hr] at this
        grind
      obtain ⟨l,hl⟩ := ih hd hdz
      refine ⟨r::l,fun x hx => ?_⟩
      have hx' : x ≠ r := fun e => hx (by simp [e])
      have hn := hl x (fun he => hx (by simp [he]))
      have := he x
      grind
    · exact ⟨[],fun x _ e => hr ⟨x,e⟩⟩

end
/-- Symmetric relation between the abscissas of the other two intersections of a line through a point of abscissa t. -/
def rel (t z x : Rat) :=
  ((x-t)*(z-t)-fp t)^2 - 4*f t*(x+z+t+A)

theorem fewRel (t : Rat) (ht : f t ≠ 0) (z : Rat) :
    Almost (fun x => rel t z x ≠ 0) := by
  have hh : Horner 2 (rel t z) := by
    let b := -t*(z-t)-fp t
    have e : rel t z = fun x => b^2-4*f t*(z+t+A)+x*(2*b*(z-t)-4*f t+x*(z-t)^2) := by
      funext x; unfold b rel; grind
    rw [e]; exact .step _ (.step _ (.const _))
  apply hh.few
  intro h
  have h0 := h 0
  have h1 := h 1
  have h2 := h (-1)
  unfold rel at h0 h1 h2
  have hz : (z-t)^2 = 0 := by grind
  have : z = t := by grind
  subst z
  grind

theorem fewDiag : Almost (fun x => rel 1 x x ≠ 0) := by
  have h : Horner 4 (fun x => rel 1 x x) := by
    let k := 1 - fp 1
    have e : (fun x => rel 1 x x) = (fun x =>
      k^2-4*f 1*(1+A)+x*((-4*k-8*f 1)+x*(2*k+4+x*(-4+x*1)))) := by
      funext; unfold k rel; grind
    rw [e]; exact .step _ (.step _ (.step _ (.step _ (.const _))))
  apply h.few
  intro bad
  exact (show rel 1 0 0 ≠ 0 by decide +kernel) (bad 0)
end Sext

/- Chords -/
namespace Sext

/-- The line of slope l through (t,v) meets the cubic at abscissas t,x,z counted with multiplicity. -/
structure Line (t v x z l : Rat) : Prop where
  point : f t = v^2
  sum : l^2 = A + t + x + z
  product : (x-t)*(z-t) = fp t - 2*l*v

variable {t v x z l : Rat}

theorem Line.factor (h : Line t v x z l) (u : Rat) :
    f u - (v+l*(u-t))^2 = (u-t)*(u-x)*(u-z) := by
  obtain ⟨ht,hs,hp⟩ := h
  unfold f at ht ⊢
  unfold fp at hp
  grind

theorem Line.onCurve (h : Line t v x z l) : f z = (v+l*(z-t))^2 := by
  have := h.factor z
  grind

theorem Line.root (h : Line t v x z l) {r : Rat} (hr : f (-r) = 0) :
    Sq ((t+r)*(x+r)*(z+r)) := by
  have e := h.factor (-r)
  rw [hr] at e
  exact ⟨v+l*(-r-t),by grind⟩

theorem Line.eqn (h : Line t v x z l) : rel t z x = 0 := by
  obtain ⟨ht,hs,hp⟩ := h
  unfold rel
  rw [hp,ht,show x+z+t+A = l^2 by grind]
  grind

theorem secant {y : Rat} (ht : f t = v^2) (hx : f x = y^2)
    (hne : x ≠ t) :
    ∃ z l, Line t v x z l ∧ l*(x-t) = y-v := by
  let l := (y-v)/(x-t)
  have hl : l*(x-t) = y-v := Rat.div_mul_cancel (by grind)
  let z := l^2-A-t-x
  have hs : l^2 = A+t+x+z := by unfold z; grind
  refine ⟨z,l,⟨ht,hs,?_⟩,hl⟩
  apply cancel (show x-t ≠ 0 by grind)
  have hh : f x - f t = (x-t)*(fp t + (x-t)*(x+2*t+A)) := by
    unfold f fp; grind
  have hh' : f x - f t = 2*v*l*(x-t)+l^2*(x-t)^2 := by
    rw [hx,ht,show y = v+l*(x-t) by grind]; grind
  rw [hh'] at hh
  grind

theorem tangent (hx : f x = v^2) (hn : v ≠ 0) :
    ∃ z l, Line x v x z l ∧ 2*v*l = fp x := by
  let l := fp x/(2*v)
  have hl : l*(2*v) = fp x := Rat.div_mul_cancel (by grind)
  exact ⟨l^2-A-2*x,l,⟨hx,by grind,by grind⟩,by grind⟩

def Roots (P : Rat → Prop) := P (b*c) ∧ P (a*c) ∧ P (a*b)
def Good (x : Rat) := (∃ y : Rat, f x = y^2) ∧ Roots (fun r => Sq (x+r) ∧ x+r ≠ 0)
def Extend (x : Rat) := Roots (fun r => Sq (r*(x+r)))
theorem roots : Roots (fun r => f (-r) = 0) := by
  unfold Roots; decide +kernel

theorem Roots.combine {P Q R : Rat → Prop} (hp : Roots P) (hq : Roots Q)
    (h : ∀ r, P r → Q r → R r) : Roots R :=
  ⟨h _ hp.1 hq.1,h _ hp.2.1 hq.2.1,h _ hp.2.2 hq.2.2⟩

theorem onP : f 0 = q^2 := by decide +kernel

theorem extMany (h : Many Good) : Many (fun x => (∃ y : Rat, f x = y^2) ∧ Extend x) := by
  intro bad
  have h0 : f 0 ≠ 0 := by decide +kernel
  obtain ⟨x,⟨⟨y,hy⟩,hx⟩,hne,ha⟩ := h.get ((Almost.out [0]).and (Almost.all bad (fewRel 0 h0)))
  obtain ⟨z,l,hl,_⟩ := secant onP hy (by simpa using hne)
  refine ⟨z,⟨⟨_,hl.onCurve⟩,?_⟩,fun hz => ha z hz hl.eqn⟩
  apply Roots.combine hx roots
  intro r hr hf
  obtain ⟨⟨d,hd⟩,hn⟩ := hr
  have hs := hl.root hf
  apply sq_cancel (y := d) (by grind)
  rw [show r*(z+r)*d^2 = (0+r)*(x+r)*(z+r) by grind]
  exact hs
end Sext

/- Doubling -/
namespace Sext

/- The 2-adic valuation of K is six. The cubic in X = Kx has integer coefficients. At level i, Kx = n/(4^(i+2)·u) with n and u odd. -/
def ai : Int := 32090573766049441
def bi : Int := -356459910398742970902858531148800
def ci : Int := 384204990821048456072219974411021202250792960000

theorem scales : (ai : Rat) = K*A ∧ (bi : Rat) = K^2*B ∧ (ci : Rat) = K^3*C :=
  by decide +kernel

def Level (i : Nat) (x : Rat) :=
  ∃ n u : Int, n % 2 = 1 ∧ u % 2 = 1 ∧ K*x*((4^(i+2)*u : Int) : Rat) = n

def G (n d : Int) := n*n*n + d*(ai*n^2 + bi*n*d + ci*d^2)
def N (n d : Int) := n*n*n*n + d*(-2*bi*n^2*d - 8*ci*n*d^2 + (bi^2-4*ai*ci)*d^3)
def numD (x : Rat) := x^4 - 2*B*x^2 - 8*C*x + B^2 - 4*A*C

theorem oddG {n d : Int} (hn : n%2 = 1) (hd : d%2 = 0) : G n d % 2 = 1 := by
  unfold G
  rw [Int.add_emod, Int.mul_emod d, hd, Int.mul_emod (n*n) n, Int.mul_emod n n, hn]
  simp

theorem oddN {n d : Int} (hn : n%2 = 1) (hd : d%2 = 0) : N n d % 2 = 1 := by
  unfold N
  rw [Int.add_emod, Int.mul_emod d, hd, Int.mul_emod (n*n*n) n, Int.mul_emod (n*n) n, Int.mul_emod n n, hn]
  simp

theorem evenD (i : Nat) (u : Int) : 4^(i+2)*u % 2 = 0 := by
  rw [Int.pow_succ, Int.mul_emod, Int.mul_emod _ 4]
  simp

theorem evalG {n d : Int} {x : Rat} (he : K*x*d = n) :
    (G n d : Rat) = K^3*f x*d^3 := by
  unfold G f
  simp only [Rat.intCast_add,Rat.intCast_mul,Rat.intCast_pow]
  rw [← he, scales.1, scales.2.1, scales.2.2]
  grind

theorem evalN {n d : Int} {x : Rat} (he : K*x*d = n) :
    (N n d : Rat) = K^4*numD x*d^4 := by
  unfold N numD
  simp only [Rat.intCast_add,Rat.intCast_mul,Rat.intCast_pow,Rat.intCast_sub,
    Rat.intCast_neg,Rat.intCast_ofNat]
  rw [← he, scales.1, scales.2.1, scales.2.2]
  grind

theorem Level.nz {i : Nat} {x : Rat} (h : Level i x) : f x ≠ 0 := by
  obtain ⟨n,u,hn,hu,he⟩ := h
  have eg := evalG he
  have hg := oddG hn (evenD i u)
  have hg' : (G n (4^(i+2)*u) : Rat) ≠ 0 := by
    rw [Ne, Rat.intCast_eq_zero_iff]; omega
  intro hf
  rw [hf, Rat.mul_zero, Rat.zero_mul] at eg
  exact hg' eg

theorem Level.next {i : Nat} {x z : Rat} (h : Level i x)
    (hz : 4*f x*z = numD x) : Level (i+1) z := by
  obtain ⟨n,u,hn,hu,he⟩ := h
  let d := (4 : Int)^(i+2)*u
  have hg := oddG hn (evenD i u)
  refine ⟨N n d,u*G n d,oddN hn (evenD i u),?_,?_⟩
  · rw [Int.mul_emod,hu,show G n d % 2 = 1 from hg]; decide
  · have eq : (4:Int)^(i+1+2)*(u*G n d) = 4*d*G n d := by
      change (4:Int)^(i+2+1)*(u*G n d) = _
      rw [Int.pow_succ]; unfold d; grind
    rw [eq, Rat.intCast_mul, Rat.intCast_mul, Rat.intCast_ofNat,evalG he,evalN he,←hz]
    grind

theorem Level.unique {i j : Nat} {x : Rat} (h : Level i x) (k : Level j x) (lt : i < j) :
    False := by
  obtain ⟨n,u,hn,hu,he⟩ := h
  obtain ⟨r,v,hr,hv,hf⟩ := k
  let l := j-i-1
  have e : j+2 = i+2+(l+1) := by unfold l; omega
  rw [e, Int.pow_add, Int.pow_succ] at hf
  have eq : n * (4^l*4*v) = r*u := by
    apply Rat.intCast_inj.mp
    simp only [Rat.intCast_mul] at he hf ⊢
    rw [← he,← hf]
    grind
  have hh := congrArg (fun t : Int => t%2) eq
  dsimp only at hh
  rw [Int.mul_emod n,Int.mul_emod r,hn,hr,hu,Int.mul_emod _ v,Int.mul_emod _ 4] at hh
  simp at hh

theorem doubles {x y z l : Rat} (h : Line x y x z l) (hl : 2*y*l = fp x) :
    4*f x*z = numD x := by
  have hs := h.sum
  have hy := h.point
  have e : 4*f x*z = (fp x)^2 - 4*f x*(A+2*x) := by
    rw [←hl,hy,show z = l^2-A-2*x by grind]
    grind
  rw [e]; unfold numD fp f; grind

theorem goodDouble {x y z l : Rat} (h : Line x y x z l)
    (hx : f x ≠ 0) (hz : f z ≠ 0) : Good z := by
  refine ⟨⟨_,h.onCurve⟩,?_⟩
  apply Roots.combine roots roots
  intro r hr _
  have hn : x+r ≠ 0 := by
    intro he; exact hx ((congrArg f (show x = -r by grind)).trans hr)
  have hn' : z+r ≠ 0 := by
    intro he; exact hz ((congrArg f (show z = -r by grind)).trans hr)
  refine ⟨sq_cancel hn ?_,hn'⟩
  rw [show (z+r)*(x+r)^2 = (x+r)*(x+r)*(z+r) by grind]
  exact h.root hr

theorem levels (i : Nat) : ∃ x, Level i x ∧ Good x := by
  induction i with
  | zero =>
    let z : Rat := 18579217/4875264
    have h : Level 0 z := ⟨809424501836135625,1,by decide,by decide,by decide +kernel⟩
    have hl : Line 0 q 0 z ((a+b+c)/2) :=
      ⟨onP,by decide +kernel,by decide +kernel⟩
    exact ⟨z,h,goodDouble hl (by decide +kernel) h.nz⟩
  | succ i ih =>
    obtain ⟨x,hx,⟨y,hy⟩,_⟩ := ih
    have hf := hx.nz
    obtain ⟨z,l,h,hl⟩ := tangent hy (by grind)
    have hz := hx.next (doubles h hl)
    exact ⟨z,hz,goodDouble h hf hz.nz⟩

theorem largeLevel (bad : List Rat) :
    ∃ n : Nat, ∀ i ≥ n, ∀ x, Level i x → x ∉ bad := by
  induction bad with
  | nil => exact ⟨0,by simp⟩
  | cons b l ih =>
    obtain ⟨n,hn⟩ := ih
    by_cases hb : ∃ j, Level j b
    · obtain ⟨j,hj⟩ := hb
      refine ⟨n+j+1,fun i hi x hx hm => ?_⟩
      rcases List.mem_cons.mp hm with e | he
      · subst x; exact hj.unique hx (by omega)
      · exact hn i (by omega) x hx he
    · refine ⟨n,fun i hi x hx hm => ?_⟩
      rcases List.mem_cons.mp hm with e | he
      · subst x; exact hb ⟨i,hx⟩
      · exact hn i hi x hx he

theorem manyGood : Many Good := by
  intro bad
  obtain ⟨i,h⟩ := largeLevel bad
  obtain ⟨x,hx,g⟩ := levels i
  exact ⟨x,g,h i (Nat.le_refl i) x hx⟩
end Sext

/- Translate -/
namespace Sext

theorem factorF (x : Rat) : f x = (x+b*c)*(x+a*c)*(x+a*b) := by
  unfold f A B C q; grind

theorem oneRoots : Roots (fun r => Sq (1+r) ∧ 1+r ≠ 0) :=
  ⟨⟨⟨4613/4840,by decide +kernel⟩,by decide +kernel⟩,
   ⟨⟨8567/13225,by decide +kernel⟩,by decide +kernel⟩,
   ⟨⟨91/45,by decide +kernel⟩,by decide +kernel⟩⟩

theorem shifted {x z l : Rat} (h : Line 1 s x z l) (hx : Extend x)
    (hn : f x ≠ 0) : Extend z := by
  have both := Roots.combine roots oneRoots
    (R := fun r => f (-r) = 0 ∧ Sq (1+r) ∧ 1+r ≠ 0) (fun _ u v => ⟨u,v⟩)
  apply Roots.combine hx both
  intro r hr H
  obtain ⟨hf,⟨d,hd⟩,h1⟩ := H
  have hn' : x+r ≠ 0 := by
    intro he; exact hn ((congrArg f (show x = -r by grind)).trans hf)
  obtain ⟨p,hp⟩ := hr
  obtain ⟨u,hu⟩ := h.root hf
  have hd' : d ≠ 0 := by grind
  apply sq_cancel (y := (x+r)*d) (by grind)
  refine ⟨p*u,?_⟩
  rw [show (p*u)^2 = p^2*u^2 by grind,←hp,←hu,hd]
  grind

theorem basePair {x r p : Rat} (hp : p*r = q) (h : Sq (r*(x+r))) :
    Pair p (x/q) := by
  have hn := qnz
  have he := Rat.div_mul_cancel (a := x) hn
  unfold Pair
  apply sq_cancel (y := r) (by grind)
  rw [show (p*(x/q)+1)*r^2 = r*(x+r) by grind]
  exact h

theorem links {x : Rat} (hx : Extend x) :
    Pair a (x/q) ∧ Pair b (x/q) ∧ Pair c (x/q) :=
  ⟨basePair (by decide +kernel) hx.1,basePair (by decide +kernel) hx.2.1,
    basePair (by decide +kernel) hx.2.2⟩

theorem cross {x z : Rat} (h : Sq (x*z+q^2)) : Pair (x/q) (z/q) := by
  unfold Pair
  apply sq_cancel qnz
  have hx := Rat.div_mul_cancel (a := x) qnz
  have hz := Rat.div_mul_cancel (a := z) qnz
  rw [show (x/q*(z/q)+1)*q^2 = x*z+q^2 by grind]
  exact h

theorem linkS {x z l : Rat} (hl : Line 1 s x z l) : Pair (x/q) (z/q) := by
  have h := hl.factor 0
  rw [onP] at h
  exact cross ⟨s+l*(0-1),by grind⟩

/-- Product of the two roots of the quadratic in z by Viète's formula. -/
theorem vieta {x z w : Rat} (hz : rel 1 z x = 0) (hw : rel 1 w x = 0)
    (hne : z ≠ w) : rel 1 0 x = (x-1)^2*z*w := by
  apply cancel (show z-w ≠ 0 by grind)
  have eq : (rel 1 0 x - (x-1)^2*z*w)*(z-w) = z*rel 1 w x-w*rel 1 z x := by
    unfold rel; grind
  rw [hw,hz] at eq
  grind

theorem constantTerm (x : Rat) :
    rel 1 0 x + q^2*(x-1)^2 = ((m-s)*(x-1)+2*s)^2 := by
  unfold rel
  rw [atS,deriv,show A = m^2-3 by have := inflect; grind,
    show q^2 = (m-s)^2-1 by have := constEq; grind]
  grind

theorem linkLast {x z w : Rat} (hz : rel 1 z x = 0) (hw : rel 1 w x = 0)
    (hne : z ≠ w) (hx : x ≠ 1) : Pair (z/q) (w/q) := by
  apply cross
  apply sq_cancel (y := x-1) (by grind)
  have e := constantTerm x
  rw [vieta hz hw hne] at e
  exact ⟨(m-s)*(x-1)+2*s,by grind⟩

theorem diff {x y z w l k : Rat} (hz : Line 1 s x z l) (hw : Line 1 s x w k)
    (hl : l*(x-1) = y-s) (hk : k*(x-1) = -y-s) (hy : y ≠ 0) : z ≠ w := by
  have hs := snz
  have hp := hz.product
  have hp' := hw.product
  intro e; subst w
  have : l = k := by grind
  grind
end Sext

/- Dujella312 -/

namespace Sext

def seed : List Rat := [a,b,c]

/-- The list represents six rationals. Rat.den is the positive denominator in lowest terms. -/
def Sextuple (L : List Rat) : Prop :=
  L.length = 6 ∧ L.Nodup ∧ 0 ∉ L ∧
  (∀ t ∈ L, ∃ d : Nat, t.den = d^2) ∧
  ∀ x ∈ L, ∀ y ∈ L, x ≠ y → ∃ r : Rat, x*y+1 = r^2

private theorem universal {L : List Rat} (h : L.Pairwise Pair) :
    ∀ x ∈ L, ∀ y ∈ L, x ≠ y → ∃ r : Rat, x*y+1 = r^2 := by
  induction L with
  | nil => simp
  | cons t l ih =>
    obtain ⟨ht,hl⟩ := List.pairwise_cons.mp h
    intro x hx y hy hne
    rcases List.mem_cons.mp hx with rfl | hx'
    · rcases List.mem_cons.mp hy with rfl | hy'
      · exact False.elim (hne rfl)
      · exact ht y hy'
    · rcases List.mem_cons.mp hy with rfl | hy'
      · exact (ht x hx').symm
      · exact ih hl x hx' y hy' hne

def Attached (x : Rat) := Pair a x ∧ Pair b x ∧ Pair c x

theorem assemble {x y z : Rat}
    (nd : [0,a,b,c,x,y,z].Nodup)
    (hx : Attached x) (hy : Attached y) (hz : Attached z)
    (hxy : Pair x y) (hxz : Pair x z) (hyz : Pair y z) :
    Sextuple (seed ++ [x,y,z]) := by
  obtain ⟨hn,hd⟩ := List.nodup_cons.mp nd
  change Sextuple [a,b,c,x,y,z]
  refine ⟨rfl,hd,hn,?_,universal ?_⟩
  · change ∀ t ∈ [a,b,c,x,y,z], SquareDen t
    simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact ⟨basicDen.1,basicDen.2.1,basicDen.2.2,
      denominator hx.1 hx.2.1,denominator hy.1 hy.2.1,denominator hz.1 hz.2.1⟩
  · simp only [List.pairwise_cons, List.forall_mem_cons, List.Pairwise.nil,
      List.not_mem_nil,false_implies,implies_true,and_true]
    exact ⟨⟨pairAB,pairAC,hx.1,hy.1,hz.1⟩,
      ⟨pairBC,hx.2.1,hy.2.1,hz.2.1⟩,⟨hx.2.2,hy.2.2,hz.2.2⟩,
      ⟨hxy,hxz⟩,hyz⟩

private theorem divide_ne {x z : Rat} (h : x ≠ z) : x/q ≠ z/q := by
  intro e
  have eq : x/q*q = z/q*q := congrArg (· * q) e
  rw [Rat.div_mul_cancel qnz,Rat.div_mul_cancel qnz] at eq
  exact h eq

theorem newTriple (bad : List Rat) :
    ∃ x z w : Rat, x ∉ bad ∧ z ∉ bad ∧ w ∉ bad ∧
      x ≠ z ∧ x ≠ w ∧ z ≠ w ∧
      Attached x ∧ Attached z ∧ Attached w ∧ Pair x z ∧ Pair x w ∧ Pair z w := by
  let L := bad.map (fun u => u*q)
  have h1 : f 1 ≠ 0 := by decide +kernel
  obtain ⟨x,⟨⟨y,hy⟩,hx⟩,h0,hout,hdiag,hex⟩ :=
    (extMany manyGood).get ((Almost.out [1,-(b*c),-(a*c),-(a*b)]).and
      ((Almost.out L).and (fewDiag.and (Almost.all L (fewRel 1 h1)))))
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h0
  have hn : f x ≠ 0 := by rw [factorF]; grind
  have hne : x ≠ 1 := by grind
  obtain ⟨z,l,hz,hl⟩ := secant atS hy hne
  obtain ⟨w,k,hw,hk⟩ := secant (y := -y) atS (by grind) hne
  have hzw := diff hz hw hl hk (by grind)
  have hxz : x ≠ z := fun e => hdiag (e.symm ▸ hz.eqn)
  have hxw : x ≠ w := fun e => hdiag (e.symm ▸ hw.eqn)
  have out : ∀ u : Rat, u ∉ L → u/q ∉ bad := by
    intro u h hu
    exact h (List.mem_map.mpr ⟨u/q,hu,Rat.div_mul_cancel qnz⟩)
  exact ⟨x/q,z/q,w/q,out x hout,out z (fun h => hex z h hz.eqn),
    out w (fun h => hex w h hw.eqn),divide_ne hxz,divide_ne hxw,divide_ne hzw,
    links hx, links (shifted hz hx hn), links (shifted hw hx hn),
    linkS hz,linkS hw,linkLast hz.eqn hw.eqn hzw hne⟩

theorem fresh (bad : List Rat) :
    ∃ L : List Rat, Sextuple (seed ++ L) ∧ ∀ u ∈ L, u ∉ bad := by
  obtain ⟨x,y,z,hx,hy,hz,xy,xz,yz,ax,ay,az,px,py,pz⟩ :=
    newTriple ([0,a,b,c] ++ bad)
  have hb : [0,a,b,c].Nodup := by decide +kernel
  refine ⟨[x,y,z],assemble ?_ ax ay az px py pz,?_⟩
  · simp only [List.mem_append,List.nodup_cons,List.mem_cons,List.not_mem_nil,
      List.nodup_nil] at hb hx hy hz ⊢
    grind
  · simp only [List.mem_append] at hx hy hz
    simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    grind

noncomputable def pick (bad : List Rat) := Classical.choose (fresh bad)

theorem pick_spec (bad : List Rat) :
    Sextuple (seed ++ pick bad) ∧ ∀ u ∈ pick bad, u ∉ bad :=
  Classical.choose_spec (fresh bad)

noncomputable def used : Nat → List Rat
  | 0 => []
  | n+1 => pick (used n) ++ used n

theorem earlier {i j : Nat} {x : Rat} (lt : i < j) (h : x ∈ pick (used i)) :
    x ∈ used j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [used,List.mem_append]
    by_cases e : i = j
    · subst j; exact .inl h
    · exact .inr (ih (by omega))

theorem disjoint {i j : Nat} {x : Rat} (h : i ≠ j)
    (hi : x ∈ pick (used i)) (hj : x ∈ pick (used j)) : False := by
  rcases Nat.lt_or_gt_of_ne h with e | e
  · exact (pick_spec _).2 _ hj (earlier e hi)
  · exact (pick_spec _).2 _ hi (earlier e hj)

noncomputable def family (i : Nat) := seed ++ pick (used i)

theorem intersection {i j : Nat} (h : i ≠ j) (x : Rat) :
    (x ∈ family i ∧ x ∈ family j) ↔ x ∈ seed := by
  unfold family
  rw [List.mem_append,List.mem_append]
  constructor
  · rintro ⟨h1,h2⟩
    rcases h1 with hs | hi
    · exact hs
    rcases h2 with hs | hj
    · exact hs
    exact False.elim (disjoint h hi hj)
  · exact fun hs => ⟨.inl hs,.inl hs⟩

theorem different {i j : Nat} (h : i ≠ j) : ∃ x ∈ family i, x ∉ family j := by
  have hp := (pick_spec (used i)).1
  have hlen := hp.1
  have hd := hp.2.1
  unfold seed at hlen hd
  cases he : pick (used i) with
  | nil => simp [he] at hlen
  | cons x xs =>
    have hi : x ∈ family i := by simp [family,he]
    refine ⟨x,hi,fun hj => ?_⟩
    have hx := (intersection h x).mp ⟨hi,hj⟩
    simp [he,List.nodup_cons] at hd
    simp [seed] at hx
    grind

/-- Dujella 3.12. Infinitely many rational Diophantine sextuples with square denominators and pairwise intersection equal to the fixed triple. -/
theorem problem_3_12 :
    ∃ F : Nat → List Rat,
      (∀ i, Sextuple (F i)) ∧
      (∀ i j, i ≠ j → ∃ x ∈ F i, x ∉ F j) ∧
      (∀ i j, i ≠ j → ∀ x : Rat,
        (x ∈ F i ∧ x ∈ F j) ↔ x ∈ [-526592/(345:Rat)^2,-12167/(132:Rat)^2,839673/(2530:Rat)^2]) :=
  ⟨family,fun i => (pick_spec (used i)).1,fun _ _ h => different h,
    fun _ _ h => intersection h⟩

#print axioms problem_3_12
end Sext

/- Equivalent set formulation -/

namespace Sext

/-- A membership predicate describes the sextuple. Its bijection with Fin 6 fixes cardinality independently of ordering. -/
def Admissible (S : Rat → Prop) : Prop :=
  (∃ t : Fin 6 → Rat, (∀ i j, t i = t j → i = j) ∧ (∀ x, S x ↔ ∃ i, t i = x)) ∧
  (¬ S 0) ∧
  (∀ x, S x → ∃ d : Nat, 0 < d ∧ x.den = d*d) ∧
  (∀ x y, S x → S y → x ≠ y → ∃ r : Rat, x*y+1 = r*r)

private theorem convert {L : List Rat} (h : Sextuple L) :
    Admissible (fun x => x ∈ L) := by
  obtain ⟨len,nd,hn,hd,hp⟩ := h
  let t : Fin 6 → Rat := fun i => L[i.val]'(by omega)
  refine ⟨⟨t,?_,?_⟩,hn,?_,?_⟩
  · intro i j eq
    have hij := List.pairwise_iff_getElem.mp nd
    apply Fin.ext
    by_cases e : i.val = j.val
    · exact e
    rcases Nat.lt_or_gt_of_ne e with h | h
    · exact False.elim (hij _ _ (by omega) (by omega) h eq)
    · exact False.elim (hij _ _ (by omega) (by omega) h eq.symm)
  · intro x
    constructor
    · intro hx
      obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hx
      exact ⟨⟨i,by omega⟩,he⟩
    · rintro ⟨i,rfl⟩
      exact List.getElem_mem _
  · intro x hx
    obtain ⟨d,e⟩ := hd x hx
    have he : x.den = d*d := by rw [e]; grind
    have hnz := x.den_nz
    exact ⟨d,by grind,he⟩
  · intro x y hx hy hxy
    obtain ⟨r,e⟩ := hp x hx y hy hxy
    exact ⟨r,by grind⟩

/-- Infinitely many pairs of sets. The first set is fixed and the second varies injectively. The intersection has cardinality three. -/
theorem infinite_pairs :
    ∃ U : Rat → Prop, ∃ V : Nat → Rat → Prop,
      Admissible U ∧ (∀ i, Admissible (V i)) ∧
      (∀ i, U ≠ V i) ∧ (∀ i j, i ≠ j → V i ≠ V j) ∧
      (a ≠ b ∧ a ≠ c ∧ b ≠ c) ∧
      (∀ i x, (U x ∧ V i x) ↔ (x = a ∨ x = b ∨ x = c)) := by
  obtain ⟨F,hF,hneq,hi⟩ := problem_3_12
  let T (n : Nat) (x : Rat) := x ∈ F n
  have inj : ∀ i j, i ≠ j → T i ≠ T j := by
    intro i j h e
    obtain ⟨x,hx,hy⟩ := hneq i j h
    have hxi : T i x := hx
    rw [e] at hxi
    exact hy hxi
  refine ⟨T 0,fun i => T (i+1),convert (hF 0),fun i => convert (hF (i+1)),
    fun i => inj _ _ (by omega),fun i j h => inj _ _ (by omega),by decide +kernel,?_⟩
  intro i x
  have he : (T 0 x ∧ T (i+1) x) ↔ x ∈ [a,b,c] := hi 0 (i+1) (by omega) x
  simpa only [List.mem_cons,List.not_mem_nil,or_false] using he

#print axioms infinite_pairs
end Sext
