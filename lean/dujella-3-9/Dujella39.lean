import Mathlib.Algebra.Algebra.Rat
import Mathlib.Tactic.LinearCombination
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.GroupTheory.Torsion
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.Tactic.IntervalCases
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Int.Interval

/-! ## Binary39 -/

open Module Submodule
namespace D39
abbrev F := ZMod 2
def vec (n x : ℕ) : Fin n → F := fun i => if x.testBit i.val then 1 else 0
theorem vec_xor (n x y : ℕ) : vec n (x ^^^ y) = vec n x + vec n y := by
  funext i
  simp only [vec,Nat.testBit_xor,Pi.add_apply]
  cases x.testBit i.val <;> cases y.testBit i.val <;> decide
def space (n : ℕ) (L : List ℕ) := span F (↑(L.map (vec n)).toFinset : Set (Fin n → F))
noncomputable def rk (n : ℕ) (L : List ℕ) := finrank F (space n L)
theorem rk_le (n : ℕ) (L : List ℕ) : rk n L ≤ L.length := by
  have h := finrank_span_finset_le_card (R := F) (L.map (vec n)).toFinset
  exact h.trans ((List.toFinset_card_le _).trans (by simp))

def lin : List ℕ → ℕ → ℕ
  | [], _ => 0
  | x::xs, a => (if a % 2 = 1 then x else 0) ^^^ lin xs (a/2)

theorem lin_mem (n : ℕ) (L : List ℕ) (a : ℕ) (P : Submodule F (Fin n → F))
    (h : ∀ x ∈ L, vec n x ∈ P) : vec n (lin L a) ∈ P := by
  induction L generalizing a with
  | nil => rw [lin,show vec n 0 = 0 by ext; simp [vec]]; exact P.zero_mem
  | cons x xs ih =>
    rw [lin,vec_xor]
    apply P.add_mem
    · split
      · exact h x (by simp)
      · have he : vec n 0 = 0 := by ext; simp [vec]
        rw [he]; exact P.zero_mem
    · exact ih _ (fun y hy => h y (by simp [hy]))

def generates (B L cert : List ℕ) : Bool := cert.map (lin B) == L

theorem span_le_of (n : ℕ) {B L cert : List ℕ} (ok : generates B L cert) :
    space n L ≤ space n B := by
  have h : cert.map (lin B) = L := beq_iff_eq.mp ok
  subst L
  apply span_le.mpr
  intro x hx
  simp only [Finset.mem_coe,List.mem_toFinset,List.mem_map] at hx
  obtain ⟨_,⟨a,_,rfl⟩,rfl⟩ := hx
  exact lin_mem n B a _ (fun b hb => subset_span (by simp; exact ⟨b,hb,rfl⟩))

def units (n : ℕ) := (List.range n).map (fun i => 2^i)
theorem full (n : ℕ) : space n (units n) = ⊤ := by
  apply top_unique
  rw [←(Pi.basisFun F (Fin n)).span_eq]
  apply span_le.mpr
  rintro _ ⟨i,rfl⟩
  apply subset_span
  simp only [Finset.mem_coe,List.mem_toFinset,units,List.mem_map,List.mem_range]
  refine ⟨_,⟨i.val,i.isLt,rfl⟩,?_⟩
  rw [Pi.basisFun_apply]
  funext j
  by_cases he : i=j
  · subst j; simp [vec]
  · simp [vec,show i.val ≠ j.val from fun h => he (Fin.ext h),
      Pi.single_eq_of_ne (Ne.symm he)]

theorem lower (n : ℕ) (L D cert : List ℕ)
    (ok : generates (L++D) (units n) cert) : n ≤ rk n L + D.length := by
  have he := span_le_of n ok
  rw [full,top_le_iff] at he
  have ht : space n L ⊔ space n D = ⊤ := by
    simpa [space,List.map_append,List.toFinset_append,span_union] using he
  have h := Submodule.finrank_sup_add_finrank_inf_eq (K:=F) (V:=Fin n → F) (space n L) (space n D)
  rw [ht,finrank_top,finrank_pi,Fintype.card_fin] at h
  have hd := rk_le n D
  unfold rk at *
  omega

theorem upper (n : ℕ) (L B cert : List ℕ) (ok : generates B L cert) :
    rk n L ≤ B.length := (finrank_mono (span_le_of n ok)).trans (rk_le n B)
end D39

/-! ## Triple39 -/

namespace D39
def a : ℚ := 338256750896/519329865153
def b : ℚ := -519329865153/338256750896
def c : ℚ := 2118453423815502078396715008/395270688488063020499821199375
def triple (u v w : ℚ) : Prop := u ≠ 0 ∧ v ≠ 0 ∧ w ≠ 0 ∧ u ≠ v ∧ u ≠ w ∧ v ≠ w ∧
  ∃ r s t : ℚ, u*v+1=r^2 ∧ u*w+1=s^2 ∧ v*w+1=t^2
theorem witness : triple a b c := by
  refine ⟨?_,?_,?_,?_,?_,?_,0,44175660045337/44098756684775,
    8926353364485863/8963306864035225,?_,?_,?_⟩ <;> norm_num [a,b,c]

structure Roots where
  u : ℤ
  v : ℤ
  w : ℤ
def E : Roots := ⟨1298283376802401,-637703335220400,-660580041582000⟩
def T : Roots := ⟨-E.w,-E.v,-E.u⟩
def cubic (r : Roots) (x : ℚ) := (x-r.u)*(x-r.v)*(x-r.w)
def scale : ℚ := 421275422609655575/9535001089
def shift : ℚ := E.u-scale^2
def αx : ℚ := scale^2*(a*b*c)
def αy : ℚ := scale^3*(a*b*c)

theorem transform (x y : ℚ) :
    (αy*y)^2 - cubic E (αx*x+shift) =
      αy^2*(y^2-(a*x+1)*(b*x+1)*(c*x+1)) := by
  have h₀ : shift-E.u = scale^2*(a*b) := by norm_num [shift,a,b]
  have h₁ : shift-E.v = scale^2*(b*c) := by norm_num [shift,scale,b,c,E]
  have h₂ : shift-E.w = scale^2*(a*c) := by norm_num [shift,scale,a,c,E]
  unfold cubic
  rw [add_sub_assoc,add_sub_assoc,add_sub_assoc,h₀,h₁,h₂]
  unfold αx αy
  ring
theorem inverseMap (x y : ℚ) :
    (αx*((x-shift)/αx)+shift=x ∧ αy*(y/αy)=y) ∧
    ((αx*x+shift-shift)/αx=x ∧ (αy*y)/αy=y) := by
  have hx : αx ≠ 0 := by norm_num [αx,scale,a,b,c]
  have hy : αy ≠ 0 := by norm_num [αy,scale,a,b,c]
  simp [hx,hy]; constructor <;> field_simp; ring

def redCount (r : Roots) (p : ℕ) : ℕ :=
  1 + ((List.range p).map fun x =>
    ((List.range p).filter fun y =>
      ((x : ℤ)-r.u)*(x-r.v)*(x-r.w) % p == (y:ℤ)^2 % p).length).sum

set_option maxHeartbeats 4000000 in
theorem torsionData :
    E.u-E.v=43999849^2 ∧ E.u-E.w=44259049^2 ∧ E.v-E.w=4782960^2 ∧
    (E.u%17,E.v%17,E.w%17) = (4,6,8) ∧ (E.u%29,E.v%29,E.w%29) = (2,6,22) ∧
    4^2 % 17 = 16 ∧ 12^2 % 29 = 28 ∧ redCount E 17=16 ∧ redCount E 29=32 := by
  decide +kernel

end D39

/-! ## Points39 -/

namespace D39
def primes : List ℕ := [2,3,5,7,13,41,47,61,73,103,113,149,233]
def gens : List ℤ := -1 :: primes.map Nat.cast
def rep : List ℤ → ℕ → ℤ
  | [], _ => 1
  | p::ps, m => (if m%2=1 then p else 1) * rep ps (m/2)

structure Entry where
  x : ℤ
  y : ℤ
  d : ℤ
  mask : ℕ
  s : ℤ
  t : ℤ

def valid (r : Roots) (P : Entry) : Bool :=
  let X := P.x-r.u*P.d^2
  let Y := P.x-r.v*P.d^2
  let Z := P.x-r.w*P.d^2
  P.d > 0 && P.mask < 2^28 && P.s != 0 && P.t != 0 &&
    P.y^2 == X*Y*Z &&
    X == rep gens P.mask * P.s^2 &&
    (if Y == 0 then X*Z else Y) == rep gens (P.mask/2^14) * P.t^2

theorem onCurve (r : Roots) (P : Entry) (ok : valid r P) :
    ((P.y:ℚ)/P.d^3)^2 = cubic r ((P.x:ℚ)/P.d^2) := by
  simp only [valid,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  have hd : (P.d:ℚ) ≠ 0 := by exact_mod_cast ne_of_gt ok.1.1.1.1.1.1
  have he : (P.y:ℚ)^2 = (P.x-r.u*(P.d:ℚ)^2)*(P.x-r.v*(P.d:ℚ)^2)*(P.x-r.w*(P.d:ℚ)^2) :=
    by exact_mod_cast ok.1.1.2
  unfold cubic
  field_simp
  linear_combination he

def entriesE : List Entry := [
  ⟨18434717483122731307680720,79058306885031575731369370665045739520,28013,2754752,8943203351,78727900032⟩,
  ⟨205575756477590805858000,92664057348302315420944897563312000,4399,11051200,633960983,1562959080⟩,
  ⟨-1333100296085788798313904,13040064683254174542549826666008960,44939,19459265,27510385,599588712⟩,
  ⟨-307245410407559064903399631,16672539824494902460966518939675019528,682025,81811841,4344595208,583366147⟩,
  ⟨3245674849686002,171874625371303506531698,1,90226048,41,6643⟩,
  ⟨-637703335220400,0,1,16385,43999849,210449517773040⟩]
theorem validE : entriesE.all (valid E) = true := by decide +kernel
def globalE := entriesE.map Entry.mask
theorem rankglobalE : rk 28 globalE = 6 := by
  apply Nat.le_antisymm
  · exact rk_le 28 globalE
  · have h := lower 28 globalE [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 65536, 131072, 262144, 524288, 1048576, 4194304, 33554432, 134217728] [64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 96, 655390, 1048576, 2097152, 4194304, 8388608, 16777216, 10629121, 33554432, 2097181, 2293819, 67108864, 42225716, 134217728] (by decide +kernel)
    simp only [List.length_cons,List.length_nil] at h
    omega

def entriesT : List Entry := [
  ⟨1878289749352080,69273131958819407314080,1,71542862,6132,67452⟩,
  ⟨7862279875666677393237,583152693038302006076465319020073,2098,8727060,11079471,1815954933⟩,
  ⟨711459061880400,2746233400374306612000,1,8749590,128820,155100⟩,
  ⟨1789962581418714241099920,177762576199205973768779625972409440,53707,8579595,77500332,8230881204⟩,
  ⟨872269302587040,10381666643412520725360,1,9316920,492,84036⟩,
  ⟨637703335220400,0,1,16385,4782960,210449517773040⟩]
theorem validT : entriesT.all (valid T) = true := by decide +kernel
def globalT := entriesT.map Entry.mask
theorem rankglobalT : rk 28 globalT = 6 := by
  apply Nat.le_antisymm
  · exact rk_le 28 globalT
  · have h := lower 28 globalT [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 65536, 131072, 1048576, 2097152, 4194304, 16777216, 33554432, 134217728] [64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 96, 655494, 1048576, 2097152, 3802924, 3148562, 4194304, 8388608, 16777216, 2130478, 33554432, 67108864, 19927815, 134217728] (by decide +kernel)
    simp only [List.length_cons,List.length_nil] at h
    omega

end D39

/-! ## Problem39 -/

namespace D39
noncomputable section
open scoped Classical
abbrev K := ↥(IntermediateField.adjoin ℚ ({Complex.I} : Set ℂ))
def curve (r : Roots) (L : Type) [Field L] : WeierstrassCurve.Affine L :=
  ⟨0,-((r.u:L)+r.v+r.w),0,(r.u:L)*r.v+r.u*r.w+(r.v:L)*r.w,-((r.u:L)*r.v*r.w)⟩
abbrev MW (r : Roots) (L : Type) [Field L] := (curve r L).Point
abbrev tors := AddCommGroup.torsion (MW E K)
abbrev Four := ZMod 4 × ZMod 4
def Halving : Prop := E.u-E.v=43999849^2 → E.u-E.w=44259049^2 → E.v-E.w=4782960^2 →
    ∃ f : Four →+ tors, Function.Injective f
end
end D39

/-! ## Four39 -/

namespace D39
section
variable {G : Type} [AddCommGroup G]
theorem modAdd (u : G) (hu : u+u+(u+u)=0) (i j : ZMod 4) :
    (i+j).val • u = i.val • u + j.val • u := by
  rw [ZMod.val_add,←add_nsmul]
  have h : (4:ℕ) • u=0 := by rw [show 4=2+2 by decide,add_nsmul,two_nsmul,hu]
  have hh := congrArg (fun n : ℕ => n • u) (Nat.mod_add_div (i.val+j.val) 4)
  dsimp only at hh
  rw [add_nsmul,mul_comm 4,mul_smul,h,smul_zero,add_zero] at hh
  exact hh

theorem independent4 (u v : G) (hu : u+u+(u+u)=0) (hv : v+v+(v+v)=0)
    (hu' : u+u ≠ 0) (hv' : v+v ≠ 0) (h : u+u ≠ v+v) :
    ∃ f : Four →+ AddCommGroup.torsion G, Function.Injective f := by
  let g : Four →+ G := AddMonoidHom.mk' (fun z : Four => z.1.val • u + z.2.val • v)
    (by
      intro i j
      simp only [Prod.fst_add,Prod.snd_add,modAdd u hu,modAdd v hv]
      abel)
  have four : ∀ z : Four, (4:ℕ) • z = 0 := by decide +kernel
  have two : ∀ z : Four, z+z=0 → z=0 ∨ z=(2,0) ∨ z=(0,2) ∨ z=(2,2) := by decide +kernel
  have pair (z : Four) (hz : z+z=0) (e : g z=0) : z=0 := by
    rcases two z hz with eq|rfl|rfl|rfl
    · exact eq
    · change (2:ℕ) • u + (0:ℕ) • v = 0 at e
      simp only [zero_smul,add_zero,two_nsmul] at e; contradiction
    · change (0:ℕ) • u + (2:ℕ) • v = 0 at e
      simp only [zero_smul,zero_add,two_nsmul] at e; contradiction
    · change (2:ℕ) • u + (2:ℕ) • v = 0 at e
      rw [two_nsmul,two_nsmul] at e
      exact (h (add_right_cancel (e.trans hv.symm))).elim
  have inj : Function.Injective g := by
    apply (injective_iff_map_eq_zero g).mpr
    intro z e
    apply pair z _ e
    apply pair (z+z)
    · simpa only [show (4:ℕ)=2+2 by decide,add_nsmul,two_nsmul] using four z
    · rw [map_add,e,zero_add]
  have hm (z : Four) : g z ∈ AddCommGroup.torsion G :=
    (AddCommGroup.mem_torsion G _).mpr (isOfFinAddOrder_iff_nsmul_eq_zero.mpr
      ⟨4,by decide,by rw [←map_nsmul,four,map_zero]⟩)
  exact ⟨g.codRestrict _ hm,fun _ _ e => inj (congrArg Subtype.val e)⟩
end
end D39

/-! ## Halves39 -/

namespace D39
open WeierstrassCurve.Affine
open scoped Classical
section
variable {F : Type} [Field F] [CharZero F] [DecidableEq F]
set_option maxHeartbeats 1000000 in
theorem halfPoint {W : WeierstrassCurve.Affine F} {r a b : F}
    (e1 : W.a₁=0) (e3 : W.a₃=0)
    (e2 : W.a₂= -(r+(r-a^2)+(r-b^2)))
    (e4 : W.a₄= r*(r-a^2)+r*(r-b^2)+(r-a^2)*(r-b^2))
    (e6 : W.a₆= -(r*(r-a^2)*(r-b^2)))
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a+b ≠ 0) (h : W.Nonsingular r 0) :
    ∃ P : W.Point, P+P = Point.some h := by
  let x := r+a*b
  let y := a*b*(a+b)
  have hy : y ≠ 0 := mul_ne_zero (mul_ne_zero ha hb) hab
  have hne : y ≠ W.negY x y := by
    simp only [negY,e1,e3,zero_mul,sub_zero]
    intro e; exact hy (by linear_combination e/2)
  have ns : W.Nonsingular x y := by
    rw [nonsingular_iff,equation_iff,e1,e3,e2,e4,e6]
    constructor
    · unfold x y;ring
    · exact Or.inr (by simpa only [negY,e1,e3] using hne)
  have hs : W.slope x x y y=a+b := by
    rw [slope_of_Y_ne rfl hne,div_eq_iff (sub_ne_zero.mpr hne)]
    simp only [negY,e1,e2,e3,e4,x,y]
    ring
  refine ⟨Point.some ns,?_⟩
  rw [Point.add_self_of_Y_ne hne,Point.some.injEq]
  simp only [hs,addY,negY,negAddY,addX,e1,e2,e3,x,y]
  constructor <;> ring
end

noncomputable def iK : K := ⟨Complex.I,IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)⟩
theorem iK_sq : iK^2 = -1 := by
  apply Subtype.ext
  exact Complex.I_sq

theorem fullFour : Halving := by
  intro _ _ _
  let W := curve E K
  have h₀ : W.Nonsingular 1298283376802401 0 := by
    norm_num [W,curve,E,nonsingular_iff,equation_iff]
  have h₁ : W.Nonsingular (-637703335220400) 0 := by
    norm_num [W,curve,E,nonsingular_iff,equation_iff]
  obtain ⟨P,hP⟩ := halfPoint (a:=43999849) (b:=44259049) rfl rfl
    (by norm_num [W,curve,E]) (by norm_num [W,curve,E]) (by norm_num [W,curve,E])
    (by norm_num) (by norm_num) (by norm_num) h₀
  have hi : iK ≠ 0 := by intro e;have := iK_sq;rw [e] at this;norm_num at this
  have he : 43999849*iK+4782960 ≠ 0 := by
    intro bad
    have h : (43999849*iK)^2=(-4782960)^2 := congrArg (· ^ 2) (eq_neg_of_add_eq_zero_left bad)
    rw [mul_pow,iK_sq] at h
    norm_num at h
  obtain ⟨Q,hQ⟩ := halfPoint (a:=43999849*iK) (b:=4782960) rfl rfl
    (by norm_num [W,curve,E,mul_pow,iK_sq]) (by norm_num [W,curve,E,mul_pow,iK_sq])
    (by norm_num [W,curve,E,mul_pow,iK_sq]) (by simp [hi]) (by norm_num) he h₁
  apply independent4 P Q
  · rw [hP];exact Point.add_self_of_Y_eq (by norm_num [W,curve,negY])
  · rw [hQ];exact Point.add_self_of_Y_eq (by norm_num [W,curve,negY])
  · rw [hP];exact Point.some_ne_zero _
  · rw [hQ];exact Point.some_ne_zero _
  · rw [hP,hQ,ne_eq,Point.some.injEq];norm_num

#print axioms fullFour
end D39

/-! ## Result39 -/

namespace D39
open WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical

theorem embedding : ∃ f : Four →+ tors, Function.Injective f :=
  fullFour (by decide) (by decide) (by decide)

theorem elliptic (r : Roots) (L : Type) [Field L] [CharZero L] (h : r=E ∨ r=T) :
    (curve r L).IsElliptic := by
  constructor
  rw [isUnit_iff_ne_zero]
  rcases h with rfl|rfl <;> norm_num [curve,T,E,Δ,b₂,b₄,b₆,b₈]

theorem equation (r : Roots) (x y : ℚ) :
    (curve r ℚ).Equation x y ↔ y^2=cubic r x := by
  rw [equation_iff]
  simp only [curve,cubic,zero_mul,add_zero]
  ring_nf

theorem nonsingularPoints (r : Roots) (h : r=E ∨ r=T) (L : List Entry)
    (ok : L.all (valid r) = true) (P : Entry) (hp : P ∈ L) :
    (curve r ℚ).Nonsingular ((P.x:ℚ)/P.d^2) ((P.y:ℚ)/P.d^3) := by
  have H := (elliptic r ℚ h).isUnit.ne_zero
  rw [←equation_iff_nonsingular_of_Δ_ne_zero H,equation]
  exact onCurve r P (List.all_eq_true.mp ok P hp)

theorem induced (x y : ℚ) :
    (curve E ℚ).Equation (αx*x+shift) (αy*y) ↔ y^2=(a*x+1)*(b*x+1)*(c*x+1) := by
  have hn : αy ≠ 0 := by norm_num [αy,scale,a,b,c]
  rw [equation,←sub_eq_zero,transform,mul_eq_zero,or_iff_right (pow_ne_zero 2 hn),sub_eq_zero]

end D39

/-! ## Place39 -/

namespace D39
noncomputable section
def incl : GaussianInt →+* K := Zsqrtd.lift ⟨iK,by rw [←sq,iK_sq];norm_num⟩
theorem incl_inj : Function.Injective incl :=
  Zsqrtd.lift_injective _ (by intro m; nlinarith [sq_nonneg m])

theorem fraction (x : K) : ∃ a b : GaussianInt, incl b ≠ 0 ∧ x=incl a/incl b := by
  obtain ⟨x,hx⟩ := x
  induction hx using IntermediateField.adjoin_induction with
  | mem x h =>
    obtain rfl := Set.mem_singleton_iff.mp h
    refine ⟨Zsqrtd.sqrtd,1,by simp,?_⟩
    rw [map_one,div_one]
    change iK=_
    simp [incl]
  | algebraMap r =>
    refine ⟨r.num,r.den,by simp [r.den_ne_zero],?_⟩
    rw [map_intCast,map_natCast,←Rat.cast_def]
    apply Subtype.ext; simp
  | add x y hx hy ih ik =>
    obtain ⟨a,b,nb,e⟩ := ih
    obtain ⟨c,d,nd,f⟩ := ik
    refine ⟨a*d+b*c,b*d,by rw [map_mul]; exact mul_ne_zero nb nd,?_⟩
    change (⟨x,hx⟩:K)+⟨y,hy⟩=_
    rw [e,f,map_add,map_mul,map_mul,map_mul];field_simp
  | inv x hx ih =>
    obtain ⟨a,b,nb,e⟩ := ih
    change ∃ a b : GaussianInt, incl b ≠ 0 ∧ (⟨x,hx⟩:K)⁻¹=_
    by_cases h : incl a = 0
    · exact ⟨0,1,by simp,by simp [e,h]⟩
    exact ⟨b,a,h,by rw [e,inv_div]⟩
  | mul x y hx hy ih ik =>
    obtain ⟨a,b,nb,e⟩ := ih
    obtain ⟨c,d,nd,f⟩ := ik
    refine ⟨a*c,b*d,by rw [map_mul]; exact mul_ne_zero nb nd,?_⟩
    change (⟨x,hx⟩:K)*⟨y,hy⟩=_
    rw [e,f,map_mul,map_mul,div_mul_div_comm]

theorem reduced (x : K) : ∃ a b : GaussianInt, IsCoprime a b ∧ incl b ≠ 0 ∧ x=incl a/incl b := by
  obtain ⟨a,b,nb,e⟩ := fraction x
  have hb : b ≠ 0 := by intro h;rw [h,map_zero] at nb;contradiction
  letI := EuclideanDomain.gcdMonoid GaussianInt
  let g := GCDMonoid.gcd a b
  have hg : g ≠ 0 := gcd_ne_zero_of_right hb
  have h1 : g*(a/g)=a := EuclideanDomain.mul_div_cancel' hg (gcd_dvd_left _ _)
  have h2 : g*(b/g)=b := EuclideanDomain.mul_div_cancel' hg (gcd_dvd_right _ _)
  have h3 : incl g ≠ 0 := by simpa using incl_inj.ne hg
  refine ⟨a/g,b/g,isCoprime_div_gcd_div_gcd hb,?_,?_⟩
  · rw [←h2,map_mul] at nb;exact right_ne_zero_of_mul nb
  · symm; rw [e,←mul_div_mul_left _ _ h3,←map_mul,←map_mul,h1,h2]

variable {k : Type} [Field k]
def Red (π : GaussianInt →+* k) (x : K) (r : k) :=
  ∃ a b : GaussianInt, π b ≠ 0 ∧ x*incl b=incl a ∧ r*π b=π a

namespace Red
variable {π : GaussianInt →+* k} {x y : K} {r s : k}
theorem unique (h : Red π x r) (g : Red π x s) : r=s := by
  obtain ⟨a,b,hb,e,f⟩ := h
  obtain ⟨c,d,hd,i,j⟩ := g
  have eq : a*d=c*b := incl_inj (by rw [map_mul,map_mul,←e,←i];ring)
  apply mul_right_cancel₀ (mul_ne_zero hb hd)
  rw [←mul_assoc,f,←map_mul,eq,map_mul,←j];ring
theorem basic (π : GaussianInt →+* k) (a : GaussianInt) : Red π (incl a) (π a) :=
  ⟨a,1,by simp,by simp,by simp⟩
theorem zero (π : GaussianInt →+* k) : Red π 0 0 := by simpa using basic π 0
theorem one (π : GaussianInt →+* k) : Red π 1 1 := by simpa using basic π 1
theorem int (π : GaussianInt →+* k) (a : ℤ) : Red π a a := by simpa using basic π a
theorem nat (π : GaussianInt →+* k) (a : ℕ) : Red π a a := by simpa using basic π a
theorem ne (h : Red π x r) (g : Red π y s) (e : r ≠ s) : x ≠ y := by
  rintro rfl; exact e (h.unique g)
theorem nz (h : Red π x r) (e : r ≠ 0) : x ≠ 0 := h.ne (zero π) e
theorem add (h : Red π x r) (g : Red π y s) : Red π (x+y) (r+s) := by
  obtain ⟨a,b,hb,e,f⟩ := h
  obtain ⟨c,d,hd,i,j⟩ := g
  refine ⟨a*d+c*b,b*d,by rw [map_mul]; exact mul_ne_zero hb hd,?_,?_⟩
  · rw [map_mul,map_add,map_mul,map_mul,←e,←i];ring
  · rw [map_mul,map_add,map_mul,map_mul,←f,←j];ring
theorem neg (h : Red π x r) : Red π (-x) (-r) := by
  obtain ⟨a,b,hb,e,f⟩ := h
  exact ⟨-a,b,hb,by simp [e],by simp [f]⟩
theorem sub (h : Red π x r) (g : Red π y s) : Red π (x-y) (r-s) := by
  simpa only [sub_eq_add_neg] using h.add g.neg
theorem mul (h : Red π x r) (g : Red π y s) : Red π (x*y) (r*s) := by
  obtain ⟨a,b,hb,e,f⟩ := h
  obtain ⟨c,d,hd,i,j⟩ := g
  refine ⟨a*c,b*d,by rw [map_mul];exact mul_ne_zero hb hd,?_,?_⟩
  · rw [map_mul,map_mul,←e,←i];ring
  · rw [map_mul,map_mul,←f,←j];ring
theorem pow (h : Red π x r) (n : ℕ) : Red π (x^n) (r^n) := by
  induction n with
  | zero => simpa using one π
  | succ n ih => rw [pow_succ,pow_succ];exact ih.mul h
theorem inv (h : Red π x r) (hr : r≠0) : Red π x⁻¹ r⁻¹ := by
  have nx := h.nz hr
  obtain ⟨a,b,hb,e,f⟩ := h
  exact ⟨b,a,by rw [←f];exact mul_ne_zero hr hb,by rw [←e,inv_mul_cancel_left₀ nx],
    by rw [←f,inv_mul_cancel_left₀ hr]⟩
theorem div (h : Red π x r) (g : Red π y s) (hs : s≠0) : Red π (x/y) (r/s) := by
  rw [div_eq_mul_inv,div_eq_mul_inv];exact h.mul (g.inv hs)
theorem cases (π : GaussianInt →+* k) (x : K) :
    (∃ r, Red π x r) ∨ (x ≠ 0 ∧ Red π x⁻¹ 0) := by
  obtain ⟨a,b,hc,hb,e⟩ := reduced x
  by_cases h : π b=0
  · have na : π a ≠ 0 := by
      obtain ⟨u,v,he⟩ := hc
      intro ha
      have H := congrArg π he
      simp [h,ha] at H
    have hn := (basic π a).nz na
    right
    rw [e,inv_div]
    exact ⟨div_ne_zero hn hb,b,a,na,div_mul_cancel₀ _ hn,by rw [h,zero_mul]⟩
  · exact Or.inl ⟨π a/π b,a,b,h,by rw [e,div_mul_cancel₀ _ hb],div_mul_cancel₀ _ h⟩
end Red
end
end D39

/-! ## Scaled39 -/

namespace D39
open WeierstrassCurve.Affine
open scoped Classical
noncomputable section
abbrev W := curve E K
abbrev G := MW E K
def A2 : ℤ := -1
def A4 : ℤ := -1264285630784571919597349762400
def A6 : ℤ := -546907189853176652858460972620151389392800000
theorem eq2 : W.a₂ = (A2:K) := by norm_num [W,curve,E,A2]
theorem eq4 : W.a₄ = (A4:K) := by norm_num [W,curve,E,A4]
theorem eq6 : W.a₆ = (A6:K) := by norm_num [W,curve,E,A6]
theorem eq1 : W.a₁ = 0 := rfl
theorem eq3 : W.a₃ = 0 := rfl

theorem coords {x y : K} (h : W.Nonsingular x y) :
    y^2=x^3+A2*x^2+A4*x+A6 := by
  have e := (nonsingular_iff _ _).mp h |>.1
  rw [equation_iff,eq1,eq3,eq2,eq4,eq6] at e
  simpa using e

variable {k : Type} [Field k] {π : GaussianInt →+* k} {t : K} {P Q : G}
def Scale (π : GaussianInt →+* k) (t : K) (P : G) (a b : k) :=
  ∃ (x y : K) (h : W.Nonsingular x y), P=Point.some h ∧ Red π (t^2*x) a ∧ Red π (t^3*y) b
theorem Scale.nz {a b : k} (h : Scale π t P a b) : P≠0 := by
  obtain ⟨x,y,ns,rfl,_,_⟩ := h
  exact Point.some_ne_zero ns
theorem slopeScale {x y u v : K} {a b c s τ : k}
    (ht : Red π t τ) (hx : Red π (t^2*x) a) (hy : Red π (t^3*y) b)
    (hu : Red π (t^2*u) c) (hs : Red π (t*W.slope x u y v) s)
    {h : W.Nonsingular x y} {g : W.Nonsingular u v}
    (hne : ¬(x=u ∧ y=W.negY u v)) :
    let X := s^2-A2*τ^2-a-c
    Scale π t (Point.some h+Point.some g) X (s*(a-X)-b) := by
  rw [Point.add_some hne]
  refine ⟨_,_,_,rfl,?_,?_⟩
  · convert (((hs.pow 2).sub ((Red.int π A2).mul (ht.pow 2))).sub hx).sub hu using 1
    simp only [addX,eq1,eq2];ring
  · let hX := (((hs.pow 2).sub ((Red.int π A2).mul (ht.pow 2))).sub hx).sub hu
    convert (hs.mul (hx.sub hX)).sub hy using 1
    simp only [addY,negY,negAddY,addX,eq1,eq2,eq3];ring

theorem secant {a b c d τ : k} (ht : Red π t τ) (tn : t≠0)
    (h : Scale π t P a b) (g : Scale π t Q c d) (hne : a≠c) :
    let s := (b-d)/(a-c)
    let X := s^2-A2*τ^2-a-c
    Scale π t (P+Q) X (s*(a-X)-b) := by
  obtain ⟨x,y,ns,rfl,hx,hy⟩ := h
  obtain ⟨u,v,ns',rfl,hu,hv⟩ := g
  have ne : x ≠ u := by intro e;subst u; exact hx.ne hu hne rfl
  apply slopeScale ht hx hy hu _ (fun e => ne e.1)
  rw [slope_of_X_ne ne]
  convert (hy.sub hv).div (hx.sub hu) (sub_ne_zero.mpr hne) using 1
  rw [←mul_sub,←mul_sub]
  field_simp

def tangent (u a b : k) := (3*a^2+2*A2*u^2*a+A4*u^4)/(b+b)
theorem doubling {a b τ : k} (ht : Red π t τ) (tn : t≠0)
    (h : Scale π t P a b) (hne : b+b≠0) :
    let s := tangent τ a b
    let X := s^2-A2*τ^2-a-a
    Scale π t (P+P) X (s*(a-X)-b) := by
  obtain ⟨x,y,ns,rfl,hx,hy⟩ := h
  have ne : y ≠ W.negY x y := by
    simp only [negY,eq1,eq3,zero_mul,sub_zero]
    exact fun e => hy.ne hy.neg (fun f => hne (eq_neg_iff_add_eq_zero.mp f)) (by rw [←mul_neg];exact congrArg _ e)
  apply slopeScale ht hx hy hx _ (fun e => ne e.2)
  rw [slope_of_Y_ne rfl ne]
  have hn := ((Red.nat π 3).mul (hx.pow 2)).add
    ((((Red.nat π 2).mul (Red.int π A2)).mul (ht.pow 2)).mul hx)
  have he := (hn.add ((Red.int π A4).mul (ht.pow 4))).div (hy.add hy) hne
  simp only [Nat.cast_ofNat] at he
  unfold tangent
  convert he using 1
  simp only [negY,eq1,eq3,eq2,eq4,zero_mul,sub_zero,sub_neg_eq_add]
  rw [←mul_add]
  have nz : y+y≠0 := by intro e;apply ne;simp only [negY,eq1,eq3,zero_mul,sub_zero];exact eq_neg_iff_add_eq_zero.mpr e
  field_simp
end
end D39

/-! ## Tiny39 -/

namespace D39
open WeierstrassCurve.Affine
open scoped Classical
noncomputable section
variable {k : Type} [Field k] {π : GaussianInt →+* k} {P : G}
def Tiny (π : GaussianInt →+* k) (P : G) :=
  P=0 ∨ ∃ t : K, t ≠ 0 ∧ Red π t 0 ∧ Scale π t P 1 1

theorem tinyOfX {x y : K} (h : W.Nonsingular x y) (nx : x≠0)
    (e : Red π x⁻¹ 0) : Tiny π (Point.some h) := by
  have hr : Red π (y^2/x^3) 1 := by
    rw [coords h,show (x^3+A2*x^2+A4*x+A6)/x^3 =
      1+A2*x⁻¹+A4*(x⁻¹)^2+A6*(x⁻¹)^3 by field_simp]
    simpa only [zero_pow (by decide : 2≠0),zero_pow (by decide : 3≠0),mul_zero,add_zero]
      using (((Red.one π).add ((Red.int π A2).mul e)).add
        ((Red.int π A4).mul (e.pow 2))).add ((Red.int π A6).mul (e.pow 3))
  have ny : y ≠ 0 := by
    intro he;apply hr.nz one_ne_zero;rw [he];simp
  have r : Red π (x^3/y^2) 1 := by simpa only [inv_div,inv_one] using hr.inv one_ne_zero
  have ht : Red π (x/y) 0 := by
    rcases Red.cases π (x/y) with ⟨a,ha⟩|⟨ne,hi⟩
    · have he : Red π ((x/y)^2) 0 := by
        rw [show (x/y)^2=x^3/y^2*x⁻¹ by field_simp]
        simpa only [one_mul] using r.mul e
      rw [←sq_eq_zero_iff.mp ((ha.pow 2).unique he)]
      exact ha
    · have he := hi.pow 2
      rw [inv_div,show (y/x)^2=y^2/x^3*x by field_simp] at he
      have h1 := he.mul e
      rw [mul_inv_cancel_right₀ nx,mul_zero] at h1
      exact (one_ne_zero (hr.unique h1)).elim
  right
  refine ⟨x/y,div_ne_zero nx ny,ht,x,y,h,rfl,?_,?_⟩
  · convert r using 1;field_simp
  · convert r using 1;field_simp

theorem twiceTiny (h2 : (2:k)≠0) (h : Tiny π P) : Tiny π (P+P) := by
  rcases h with rfl|⟨t,nt,ht,g⟩
  · exact Or.inl (zero_add _)
  have H := doubling ht nt g (by rw [one_add_one_eq_two];exact h2)
  have ha : (tangent (0:k) 1 1)^2 - (A2:k)*0^2-1-1 = 1/(2:k)^2 := by
    unfold tangent;rw [one_add_one_eq_two];field_simp;ring
  obtain ⟨x,y,ns,e,hx,_⟩ := H
  rw [ha] at hx
  have n := hx.nz (by simp [h2])
  rw [e]
  apply tinyOfX ns (right_ne_zero_of_mul n)
  have r := (ht.pow 2).div hx (by simp [h2])
  rw [show t^2/(t^2*x)=x⁻¹ by field_simp
      ,zero_pow (by decide : 2≠0),zero_div] at r
  exact r

def stepN (a : k) := 3*a^2+2*A2*a+A4
theorem rootTiny {x y : K} {a : k} (h : W.Nonsingular x y) (hx : Red π x a)
    (hy : Red π y 0) (hn : stepN a ≠ 0) : Tiny π (Point.some h+Point.some h) := by
  by_cases he : y=W.negY x y
  · exact Or.inl (Point.add_self_of_Y_eq he)
  rw [Point.add_self_of_Y_ne he]
  let N := 3*x^2+2*A2*x+A4
  let d := y+y
  have hd : d ≠ 0 := by
    intro e;apply he;simp only [negY,eq1,eq3,zero_mul,sub_zero];exact eq_neg_iff_add_eq_zero.mpr e
  have hs : W.slope x x y y=N/d := by
    rw [slope_of_Y_ne rfl he];simp [negY,eq1,eq2,eq3,eq4,N,d]
  have rd : Red π d 0 := by simpa only [zero_add] using hy.add hy
  have rn : Red π N (stepN a) := by
    have e := (((Red.nat π 3).mul (hx.pow 2)).add (((Red.nat π 2).mul (Red.int π A2)).mul hx)).add (Red.int π A4)
    simpa only [Nat.cast_ofNat] using e
  let X := W.addX x x (W.slope x x y y)
  have H : Red π (X*d^2) ((stepN a)^2) := by
    have eq : X*d^2=N^2-((A2:K)+x+x)*d^2 := by
      unfold X;rw [addX,hs,eq1,eq2];field_simp;ring
    rw [eq]
    simpa only [zero_pow (by decide : 2≠0),mul_zero,sub_zero]
      using (rn.pow 2).sub ((((Red.int π A2).add hx).add hx).mul (rd.pow 2))
  have nx := left_ne_zero_of_mul (H.nz (pow_ne_zero _ hn))
  apply tinyOfX _ nx
  have J := (rd.pow 2).div H (pow_ne_zero _ hn)
  rw [show d^2/(X*d^2)=X⁻¹ by field_simp,zero_pow (by decide : 2≠0),zero_div] at J
  exact J
end
end D39

/-! ## TestTiny39 -/

namespace D39
open WeierstrassCurve.Affine
open scoped Classical
noncomputable section
variable {k : Type} [Field k] [DecidableEq k] {π : GaussianInt →+* k}
def test (q : ℕ) : ℕ → k → k → Bool
 | 0,_,_ => false
 | n+1,a,b =>
   if b=0 then decide (stepN a ≠ 0)
   else
     let s := stepN a*(b+b)^q
     let X := s^2-A2*1^2-a-a
     decide (s*(b+b)=stepN a) && test q n X (s*(a-X)-b)

def finiteCheck (p : ℕ) [Fact (Nat.Prime p)] (n : ℕ) :=
  (List.range p).all fun i => (List.range p).all fun j =>
    decide (let a : ZMod p := i; let b : ZMod p := j
            b^2=a^3+A2*a^2+A4*a+A6 → test (p-2) n a b = true)

theorem readCheck {p : ℕ} [Fact (Nat.Prime p)] {n : ℕ} (h : finiteCheck p n = true) :
    ∀ a b : ZMod p, b^2=a^3+A2*a^2+A4*a+A6 → test (p-2) n a b = true := by
  intro a b
  have g := List.all_eq_true.mp (List.all_eq_true.mp h a.val
    (List.mem_range.mpr a.val_lt)) b.val (List.mem_range.mpr b.val_lt)
  simpa only [ZMod.natCast_zmod_val] using of_decide_eq_true g

theorem testOK {a b : k} {P : G} (h2 : (2:k)≠0) (h : Scale π 1 P a b) (n : ℕ)
    {q : ℕ} (ok : test q n a b = true) : Tiny π ((2^n:ℕ) • P) := by
  induction n generalizing P a b with
  | zero => simp [test] at ok
  | succ n ih =>
    rw [test] at ok
    rw [pow_succ,mul_smul,two_nsmul]
    split at ok
    · rename_i hb
      subst b
      obtain ⟨x,y,ns,rfl,hx,hy⟩ := h
      simp only [one_pow,one_mul] at hx hy
      have he := rootTiny ns hx hy (of_decide_eq_true ok)
      generalize Point.some ns+Point.some ns = Q at he ⊢
      clear ih
      induction n with
      | zero => simpa using he
      | succ n ih =>
        rw [pow_succ',mul_smul,two_nsmul]
        exact twiceTiny h2 ih
    · rename_i hb
      have nz : b+b ≠0 := by rw [←two_mul];exact mul_ne_zero h2 hb
      obtain ⟨e,g⟩ := Bool.and_eq_true_iff.mp ok
      have hs : stepN a*(b+b)^q = tangent 1 a b := by
        unfold tangent
        rw [eq_div_iff nz]
        simpa only [stepN,one_pow,mul_one] using of_decide_eq_true e
      have d := doubling (Red.one π) one_ne_zero h nz
      rw [←hs] at d
      exact ih d g

theorem reduceAll {q : ℕ} (π : GaussianInt →+* k) (n : ℕ) (h2 : (2:k)≠0)
    (h : ∀ a b : k, b^2=a^3+A2*a^2+A4*a+A6 → test q n a b = true) (P : G) : Tiny π ((2^n:ℕ) • P) := by
  have ht : Tiny π P ∨ ∃ a b : k, Scale π 1 P a b ∧ b^2=a^3+A2*a^2+A4*a+A6 := by
    cases P with
    | zero => exact Or.inl (Or.inl rfl)
    | @some x y ns =>
      rcases Red.cases π x with ⟨a,ha⟩|⟨nx,he⟩
      · have hr := (((ha.pow 3).add ((Red.int π A2).mul (ha.pow 2))).add
          ((Red.int π A4).mul ha)).add (Red.int π A6)
        rw [←coords ns] at hr
        rcases Red.cases π y with ⟨b,hb⟩|⟨ny,hi⟩
        · exact Or.inr ⟨a,b,⟨x,y,ns,rfl,by simpa,by simpa⟩,(hb.pow 2).unique hr⟩
        have H := hr.mul (hi.pow 2)
        rw [←mul_pow,mul_inv_cancel₀ ny,one_pow,zero_pow (by decide : 2≠0),mul_zero] at H
        exact (one_ne_zero ((Red.one π).unique H)).elim
      · exact Or.inl (tinyOfX ns nx he)
  rcases ht with ht | ⟨a,b,hp,e⟩
  · clear h
    induction n with
    | zero => simpa
    | succ n ih => rw [pow_succ',mul_smul,two_nsmul];exact twiceTiny h2 ih
  · exact testOK h2 hp n (h a b e)

set_option maxHeartbeats 6000000
local instance p17 : Fact (Nat.Prime 17) := ⟨by decide⟩
local instance p29 : Fact (Nat.Prime 29) := ⟨by decide⟩
theorem check17 : finiteCheck 17 2 = true := by decide +kernel
theorem check29 : finiteCheck 29 3 = true := by decide +kernel
end
end D39

/-! ## Multiple39 -/

namespace D39
open WeierstrassCurve.Affine
open scoped Classical
noncomputable section
variable {k : Type} [Field k] {π : GaussianInt →+* k} {P Q : G} {t : K}
def Small (π : GaussianInt →+* k) (t : K) (P : G) (a : k) :=
  Scale π t P (1/a^2) (1/a^3)

theorem smallAdd {a b : k} (ht : Red π t 0) (tn : t≠0)
    (ha : a≠0) (hb : b≠0) (hab : a+b≠0) (hne : a≠b)
    (h : Small π t P a) (g : Small π t Q b) : Small π t (P+Q) (a+b) := by
  have ne : 1/a^2 ≠ 1/b^2 := by
    intro e
    have he : a^2=b^2 := by field_simp at e;exact e.symm
    exact hab (eq_neg_iff_add_eq_zero.mp ((sq_eq_sq_iff_eq_or_eq_neg.mp he).resolve_left hne))
  have H := secant ht tn h g ne
  have e : (1/a^3-1/b^3)/(1/a^2-1/b^2) = (a^2+a*b+b^2)/(a*b*(a+b)) := by
    rw [div_eq_iff (sub_ne_zero.mpr ne)]
    field_simp;ring
  dsimp only at H
  rw [e] at H
  let s := (a^2+a*b+b^2)/(a*b*(a+b))
  have ex : s^2-A2*(0:k)^2-1/a^2-1/b^2=1/(a+b)^2 := by
    unfold s;field_simp;ring
  rw [ex,show s*(1/a^2-1/(a+b)^2)-1/a^3=1/(a+b)^3 by unfold s;field_simp;ring] at H
  exact H

theorem smallTwo (ht : Red π t 0) (tn : t≠0)
    (h2 : (2:k)≠0) (h : Scale π t P 1 1) : Small π t (P+P) 2 := by
  have H := doubling ht tn h (by rw [one_add_one_eq_two];exact h2)
  dsimp only at H
  rw [show tangent (0:k) 1 1=3/2 by unfold tangent;rw [one_add_one_eq_two];ring,
    show ((3:k)/2)^2-A2*0^2-1-1=1/2^2 by field_simp;ring,
    show (3:k)/2*(1-1/2^2)-1=1/2^3 by field_simp;ring] at H
  exact H

theorem smallMul (ht : Red π t 0) (tn : t≠0)
    (h2 : (2:k)≠0) (h3 : (3:k)≠0) (h : Scale π t P 1 1)
    (n : ℕ) (hn : (n:k)≠0) : Small π t (n • P) (n:k) := by
  have h1 : Small π t P 1 := by simpa [Small]
  have hh := smallTwo ht tn h2 h
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hl : n≤2
    · interval_cases n
      · simp at hn
      · simpa
      · simpa [two_nsmul] using hh
    by_cases he : (n:k)=1 ∨ (n:k)=2
    · have eq : ((n-2:ℕ):k)=(n:k)-2 := by rw [Nat.cast_sub (by omega : 2≤n)];simp
      rcases he with he|he
      · have hn1 : ((n-2:ℕ):k)≠0 := by
          rw [eq,he];intro H;apply one_ne_zero (α:=k);linear_combination -H
        have hn2 : ((n-2:ℕ):k)≠2 := by
          rw [eq,he];intro H;apply h3;linear_combination -H
        have e : ((n-2:ℕ):k)+2=(n:k) := by rw [eq,sub_add_cancel]
        have H := smallAdd ht tn hn1 h2 (by rwa [e]) hn2 (ih _ (by omega) hn1) hh
        rw [e,←two_nsmul,←add_nsmul,show n-2+2=n by omega] at H
        exact H
      · have e3 : ((n-3:ℕ):k)=(n:k)-3 := by rw [Nat.cast_sub (by omega : 3≤n)];simp
        have hn1 : ((n-3:ℕ):k)≠0 := by
          rw [e3,he];intro H;apply one_ne_zero (α:=k);linear_combination -H
        have hn2 : ((n-3:ℕ):k)≠3 := by
          rw [e3,he];intro H;apply mul_ne_zero h2 h2;linear_combination -H
        have e : ((n-3:ℕ):k)+3=(n:k) := by rw [e3,sub_add_cancel]
        have hlt : 3<n := by
          by_contra! hn'
          obtain rfl : n=3 := by omega
          norm_num at he
          apply one_ne_zero (α:=k);linear_combination he
        have H3 : Small π t (3 • P) 3 := by simpa using ih 3 hlt (by simpa using h3)
        have H := smallAdd ht tn hn1 h3 (by rwa [e]) hn2 (ih _ (by omega) hn1) H3
        rw [e,←add_nsmul,show n-3+3=n by omega] at H
        exact H
    have eq : ((n-1:ℕ):k)=(n:k)-1 := by rw [Nat.cast_sub (by omega : 1≤n)];simp
    have hn1 : ((n-1:ℕ):k)≠0 := by rw [eq];exact sub_ne_zero.mpr (fun e => he (Or.inl e))
    have hn2 : ((n-1:ℕ):k)≠1 := by
      intro e;apply he;right;rw [eq] at e;linear_combination e
    have e : ((n-1:ℕ):k)+1=(n:k) := by rw [eq,sub_add_cancel]
    have H := smallAdd ht tn hn1 one_ne_zero (by rwa [e]) hn2 (ih _ (by omega) hn1) h1
    rw [e,←succ_nsmul,show n-1+1=n by omega] at H
    exact H
end
end D39

/-! ## Order39 -/

namespace D39
open WeierstrassCurve.Affine
open scoped Classical
noncomputable section

theorem noTiny {k : Type} [Field k] {π : GaussianInt →+* k} {P : G}
    (h2 : (2:k)≠0) (h3 : (3:k)≠0) (h : Tiny π P)
    {n : ℕ} (hn : (n:k)≠0) (e : n • P=0) : P=0 := by
  rcases h with g|⟨t,nt,ht,hg⟩
  · exact g
  exact ((Scale.nz (smallMul ht nt h2 h3 hg n hn)) e).elim

local instance prime17 : Fact (Nat.Prime 17) := ⟨by decide⟩
local instance prime29 : Fact (Nat.Prime 29) := ⟨by decide⟩
def place17 : GaussianInt →+* ZMod 17 := Zsqrtd.lift ⟨4,by decide +kernel⟩
def place29 : GaussianInt →+* ZMod 29 := Zsqrtd.lift ⟨12,by decide +kernel⟩
theorem exponentFour (P : G) (n : ℕ) (hn : 0<n) (e : n • ((4:ℕ) • P)=0) :
    (4:ℕ) • P=0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : 17 ∣ n
    · obtain ⟨m,rfl⟩ := h
      let Q := m • P
      have e1 : (17:ℕ) • ((4:ℕ) • Q)=0 := by
        unfold Q;rw [smul_comm (4:ℕ) m,←mul_smul];exact e
      have e2 : (17:ℕ) • ((8:ℕ) • Q)=0 := by
        rw [show (8:ℕ)=4+4 by decide,add_nsmul,smul_add,e1,zero_add]
      have h8 : (8:ℕ) • Q=0 := noTiny (π:=place29) (by decide) (by decide)
        (reduceAll place29 3 (by decide) (readCheck check29) Q) (by decide) e2
      have h4 : (4:ℕ) • Q=0 := by
        rw [show (17:ℕ)=8*2+1 by decide,add_nsmul,mul_smul,show (2:ℕ) • ((4:ℕ) • Q) = 0 by
          rw [←mul_smul];exact h8,smul_zero,zero_add,one_smul] at e1
        exact e1
      exact ih m (by omega) (by omega) (by rw [smul_comm];exact h4)
    · exact noTiny (π:=place17) (by decide) (by decide)
        (reduceAll place17 2 (by decide) (readCheck check17) P)
        (fun hn' => h ((ZMod.natCast_eq_zero_iff _ _).mp hn')) e

theorem fourKills (P : tors) : (4:ℕ) • (P:G)=0 := by
  obtain ⟨n,hn,e⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp ((AddCommGroup.mem_torsion G P.val).mp P.property)
  exact exponentFour P n hn (by rw [smul_comm,e,smul_zero])

def label (P : G) : Fin 4 :=
  match P with
  | .zero => 0
  | @WeierstrassCurve.Affine.Point.some _ _ _ x _ _ =>
    if x=(E.u:K) then 1 else if x=(E.v:K) then 2 else 3

theorem rootOfTwo {x y : K} (h : W.Nonsingular x y)
    (e : Point.some h+Point.some h=0) : y=0 ∧ (x=(E.u:K) ∨ x=(E.v:K) ∨ x=(E.w:K)) := by
  have he : y=W.negY x y := by
    by_contra bad
    rw [Point.add_self_of_Y_ne bad] at e
    exact (Point.some_ne_zero _) e
  rw [negY,eq1,eq3,zero_mul,sub_zero,sub_zero] at he
  have hz : y=0 := by linear_combination he/2
  have eq := (nonsingular_iff _ _).mp h |>.1
  rw [equation_iff] at eq
  have hr : (x-E.u)*(x-E.v)*(x-E.w)=0 := by
    simp only [W,curve,hz] at eq
    linear_combination -eq
  simp only [mul_eq_zero,sub_eq_zero,or_assoc] at hr
  exact ⟨hz,hr⟩

theorem labelInj {P Q : G} (hp : P+P=0) (hq : Q+Q=0) (e : label P=label Q) : P=Q := by
  cases P with
  | zero =>
    cases Q with
    | zero => rfl
    | some h => simp only [label] at e;split_ifs at e <;> contradiction
  | @some x y h =>
    cases Q with
    | zero => simp only [label] at e;split_ifs at e <;> contradiction
    | @some u v g =>
      obtain ⟨ey,hx⟩ := rootOfTwo h hp
      obtain ⟨ev,hu⟩ := rootOfTwo g hq
      rw [Point.some.injEq]
      refine ⟨?_,ey.trans ev.symm⟩
      simp only [label] at e
      split_ifs at e <;> first | contradiction | grind

theorem torsionDone : Nonempty (tors ≃+ Four) := by
  let D := fun P : tors => (P:G)+(P:G)
  let f : G → tors := Function.invFun D
  have dd (P : tors) : D P+D P=0 := by
    have h := fourKills P
    rw [show (4:ℕ)=2+2 by decide,add_nsmul,two_nsmul] at h
    exact h
  let L := fun P : tors => (P:G)-(f (D P):G)
  have ll (P : tors) : L P+L P=0 := by
    have he : D (f (D P))=D P := Function.invFun_eq ⟨P,rfl⟩
    unfold L
    rw [sub_add_sub_comm] 
    exact sub_eq_zero.mpr he.symm
  let g := fun P : tors => (label (D P),label (L P))
  have inj : Function.Injective g := by
    intro P Q e
    have h := labelInj (dd P) (dd Q) (congrArg Prod.fst e)
    have j := labelInj (ll P) (ll Q) (congrArg Prod.snd e)
    unfold L at j;rw [h] at j
    exact Subtype.ext (sub_left_inj.mp j)
  haveI : Finite tors := Finite.of_injective g inj
  letI := Fintype.ofFinite tors
  obtain ⟨u,hu⟩ := embedding
  have hle := Fintype.card_le_of_injective g inj
  have eq : Fintype.card Four=Fintype.card tors := by
    apply le_antisymm (Fintype.card_le_of_injective u hu)
    simpa [Four,ZMod.card] using hle
  exact ⟨(AddEquiv.ofBijective u ((Fintype.bijective_iff_injective_and_card u).mpr ⟨hu,eq⟩)).symm⟩
#print axioms torsionDone
end
end D39

/-! ## Character39 -/

namespace D39
open WeierstrassCurve.Affine
open scoped Classical
noncomputable section
abbrev H (r : Roots) := MW r ℚ
def par (p : ℕ) (x : ℚ) : F := (padicValRat p x : F)
theorem twos (a : F) : a+a=0 := by rw [←two_mul, show (2:F)=0 by decide,zero_mul]
theorem parSq (p : ℕ) [Fact (Nat.Prime p)] (x : ℚ) : par p (x^2)=0 := by
  by_cases h : x=0
  · simp [h,par]
  rw [sq,par,padicValRat.mul h h,Int.cast_add,twos]
theorem parMul (p : ℕ) [Fact (Nat.Prime p)] {x y : ℚ} (hx : x≠0) (hy : y≠0) :
    par p (x*y)=par p x+par p y := by rw [par,padicValRat.mul hx hy,Int.cast_add];rfl

def δ (r : Roots) : ℚ := (r.v-r.u:ℚ)*(r.v-r.w:ℚ)
theorem deltaSq (r : Roots) (h : r=E ∨ r=T) :
    δ r ≠ 0 ∧ ∃ t : ℚ, δ r= -(t^2) := by
  rcases h with rfl|rfl
  · exact ⟨by norm_num [δ,E],43999849*4782960,by norm_num [δ,E]⟩
  · exact ⟨by norm_num [δ,T,E],4782960*43999849,by norm_num [δ,T,E]⟩

def χx (r : Roots) (P : H r) : ℚ :=
  match P with
  | .zero => 1
  | @WeierstrassCurve.Affine.Point.some _ _ _ x _ _ => x-r.v

theorem chord {r : Roots} {x y u v : ℚ}
    (h : (curve r ℚ).Nonsingular x y) (g : (curve r ℚ).Nonsingular u v)
    (ne : ¬(x=u ∧ y=(curve r ℚ).negY u v)) :
    let W' := curve r ℚ
    let m := W'.slope x u y v
    let d := y-m*(x-r.v)
    let X := x-r.v
    let Y := u-r.v
    let Z := W'.addX x u m-r.v
    X*Y*Z=d^2 ∧ X*Y+X*Z+Y*Z+2*m*d=δ r := by
  intro W' m d X Y Z
  have hx := (equation r _ _).mp (((curve r ℚ).nonsingular_iff _ _).mp h).1
  have hu := (equation r _ _).mp (((curve r ℚ).nonsingular_iff _ _).mp g).1
  have e : X*Y+X*Z+Y*Z+2*m*d=δ r := by
    by_cases he : x=u
    · subst u
      have hs : y=v := by
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hx.trans hu.symm) with H|H
        · exact H
        · exact (ne ⟨rfl,by simpa [curve,negY] using H⟩).elim
      subst v
      have hne := fun e => ne ⟨rfl,e⟩
      have h' := (eq_div_iff (sub_ne_zero.mpr hne)).mp (slope_of_Y_ne rfl hne)
      change m * _ = _ at h'
      simp only [X,Y,Z,W',curve,addX,d,δ]
      simp only [curve,negY] at h'
      linear_combination h'
    · have hs : m*(x-u)=y-v := (eq_div_iff (sub_ne_zero.mpr he)).mp (slope_of_X_ne he)
      apply mul_left_cancel₀ (sub_ne_zero.mpr he)
      simp only [X,Y,Z,W',curve,addX,d,δ]
      unfold cubic at hx hu
      linear_combination hx - hu + (2*y-m*(x-u)+v-y)*hs
  refine ⟨?_,e⟩
  unfold cubic at hx
  simp only [X,Y,Z,W',curve,addX,d,δ] at e ⊢
  linear_combination (x-r.v)*e - hx

theorem sumChar (p : ℕ) [Fact (Nat.Prime p)] {a b c t D : ℚ}
    (nz : D≠0) (hs : ∃ v : ℚ, D= -(v^2)) (m : ℚ)
    (h : a*b*c=t^2) (g : a*b+a*c+b*c+2*m*t=D) :
    par p a+par p b+par p c=0 := by
  have hd : par p D=0 := by obtain ⟨v,rfl⟩ := hs; simpa only [par,padicValRat.neg] using parSq p v
  have hz : par p 0=0 := by simp [par]
  have pair {x y : ℚ} (e : x*y=D) : par p x+par p y=0 := by
    have H : x*y≠0 := by rwa [e]
    rw [←parMul p (left_ne_zero_of_mul H) (right_ne_zero_of_mul H),e,hd]
  by_cases ha : a=0
  · subst a; simp at h
    have ht := sq_eq_zero_iff.mp h.symm
    rw [hz,zero_add];exact pair (by simpa [ht] using g)
  by_cases hb : b=0
  · subst b; simp at h
    have ht := sq_eq_zero_iff.mp h.symm
    rw [hz,add_zero];exact pair (by simpa [ht] using g)
  by_cases hc : c=0
  · subst c; simp at h
    have ht := sq_eq_zero_iff.mp h.symm
    rw [hz,add_zero];exact pair (by simpa [ht] using g)
  rw [←parMul p ha hb,←parMul p (mul_ne_zero ha hb) hc,h,parSq]

def charMap (r : Roots) (hr : r=E ∨ r=T) (p : ℕ) [Fact (Nat.Prime p)] : H r →+ F :=
  AddMonoidHom.mk' (fun P => par p (χx r P)) (by
    rintro (_|@⟨x,y,h⟩) (_|@⟨u,v,g⟩)
    any_goals simp [χx,par,←Point.zero_def]
    by_cases he : x=u ∧ y=(curve r ℚ).negY u v
    · rw [Point.add_of_Y_eq he.1 he.2]
      change par p 1 = par p (x-r.v) + par p (u-r.v)
      rw [he.1,twos];simp [par]
    · rw [Point.add_some he]
      have H := chord h g he
      have H' := sumChar p (deltaSq r hr).1 (deltaSq r hr).2 _ H.1 H.2
      exact (add_left_cancel (H'.trans (twos _).symm)))
end
end D39

/-! ## Independence39 -/

namespace D39
open WeierstrassCurve.Affine
open scoped Classical
noncomputable section

theorem killsTwo (r : Roots) (hr : r=E ∨ r=T) (p : ℕ) [Fact (Nat.Prime p)]
    (P : H r) (h : (2:ℤ) • P=0) : charMap r hr p P=0 := by
  cases P with
  | zero => exact map_zero _
  | @some x y ns =>
    rw [two_zsmul] at h
    have he : y=(curve r ℚ).negY x y := by
      by_contra bad
      rw [Point.add_self_of_Y_ne bad] at h
      exact (Point.some_ne_zero _) h
    simp only [negY,curve,zero_mul,sub_zero] at he
    have hz : y=0 := by linear_combination he/2
    have e := (equation r x y).mp (((curve r ℚ).nonsingular_iff _ _).mp ns).1
    rw [hz,zero_pow (by decide : 2≠0),eq_comm] at e
    simp only [cubic,mul_eq_zero,sub_eq_zero] at e
    change par p (x-r.v) = 0
    rcases e with (h0|h1)|h2
    case inl.inr => subst x; simp [par]
    all_goals subst x
    all_goals
      have hn : ∀ t : ℚ, par p (-(t^2))=0 := by
        intro t;simpa only [par,padicValRat.neg] using parSq p t
      rcases hr with rfl | rfl
    · convert parSq p 43999849 using 2;norm_num [E]
    · convert parSq p 4782960 using 2;norm_num [T,E]
    · convert hn 4782960 using 2;norm_num [E]
    · convert hn 43999849 using 2;norm_num [T,E]

abbrev I := Fin 5
structure Sample where
  r : Roots
  hr : r=E ∨ r=T
  data : List Entry
  ok : data.all (valid r)=true
  avoids : (data.take 5).all (fun u => u.x-r.v*u.d^2 != 0) = true
  len : 5 ≤ data.length

def Sample.item (s : Sample) (i : I) := s.data[i.val]'(i.isLt.trans_le s.len)
def Sample.pt (s : Sample) (i : I) : H s.r :=
  Point.some (nonsingularPoints s.r s.hr _ s.ok (s.item i) (List.getElem_mem _))
def sampleE : Sample := ⟨E,Or.inl rfl,entriesE,validE,by decide +kernel,by decide⟩
def sampleT : Sample := ⟨T,Or.inr rfl,entriesT,validT,by decide +kernel,by decide⟩

theorem Sample.value (s : Sample) (p : ℕ) [Fact (Nat.Prime p)] (i : I) :
    charMap s.r s.hr p (s.pt i) = par p (rep gens ((s.item i).mask/2^14)) := by
  let u := s.item i
  have ok := List.all_eq_true.mp s.ok u (List.getElem_mem _)
  simp only [valid,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,bne_iff_ne] at ok
  have hd : (u.d:ℚ)≠0 := by exact_mod_cast ne_of_gt ok.1.1.1.1.1.1
  have hs : (u.t:ℚ)≠0 := by exact_mod_cast ok.1.1.1.2
  have hm : u ∈ s.data.take 5 := by
    have hil : i.val < (s.data.take 5).length := by rw [List.length_take];have := s.len;have := i.isLt;omega
    have hh := List.getElem_mem hil
    rw [List.getElem_take] at hh;exact hh
  have nh : u.x-s.r.v*u.d^2≠0 := by simpa using List.all_eq_true.mp s.avoids u hm
  have he : (u.x:ℚ)-s.r.v*(u.d:ℚ)^2=rep gens (u.mask/2^14)*(u.t:ℚ)^2 :=
    by have e := ok.2;rw [if_neg nh] at e;exact_mod_cast e
  change par p ((u.x:ℚ)/u.d^2-s.r.v)=_
  have ee : (u.x:ℚ)/u.d^2-s.r.v = (rep gens (u.mask/2^14):ℚ)*(u.t/u.d:ℚ)^2 := by
    field_simp;linear_combination he
  change _=par p (rep gens (u.mask/2^14))
  rw [ee]
  by_cases e : (rep gens (u.mask/2^14):ℚ)=0
  · rw [e,zero_mul]
  rw [parMul p e (pow_ne_zero _ (div_ne_zero hs hd)),parSq,add_zero]

def digit (m : ℤ) (p : ℕ) : F := if (p:ℤ) ∣ m then 1 else 0
theorem parInt (m : ℤ) (p : ℕ) [hp : Fact (Nat.Prime p)] (h : ¬(p:ℤ)^2 ∣ m) :
    par p m=digit m p := by
  unfold digit
  split
  next he =>
    obtain ⟨a,ha⟩ := he
    have nd : ¬(p:ℤ) ∣ a := by
      rintro ⟨w,hw⟩;apply h;exact ⟨w,by rw [ha,hw];ring⟩
    have nz : a ≠ 0 := by rintro rfl;exact nd (dvd_zero _)
    have pp := hp.out.pos
    rw [ha,Int.cast_mul,Int.cast_natCast,parMul p (by positivity) (by exact_mod_cast nz)]
    simp [par,padicValRat.self hp.out.one_lt,padicValInt.eq_zero_of_not_dvd nd]
  next he => simp [par,padicValInt.eq_zero_of_not_dvd he]

end
end D39

/-! ## Detect39 -/

namespace D39
open WeierstrassCurve.Affine
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000

def entries (s : Sample) (p : ℕ) (i : I) := digit (rep gens ((s.item i).mask/2^14)) p
def Independent (s : Sample) :=
  ∀ v : I → F, (∀ p : ℕ, Fact (Nat.Prime p) →
      (∑ i, v i * par p (rep gens ((s.item i).mask/2^14))) =0) → ∀ i, v i=0

theorem evalRow {v : I → F} {s : Sample}
    (h : ∀ p : ℕ, Fact (Nat.Prime p) → (∑ i, v i * par p (rep gens ((s.item i).mask/2^14)))=0)
    (p : ℕ) (hp : Nat.Prime p) (a b c d e : F)
    (ok : ∀ i : I, ¬(p:ℤ)^2 ∣ rep gens ((s.item i).mask/2^14))
    (eq : ∀ i : I, entries s p i = ![a,b,c,d,e] i) :
    v 0*a+v 1*b+v 2*c+v 3*d+v 4*e=0 := by
  letI : Fact p.Prime := ⟨hp⟩
  have H := h p this
  have he (i : I) : par p (rep gens ((s.item i).mask/2^14))= ![a,b,c,d,e] i :=
    (parInt _ p (ok i)).trans (eq i)
  simp_rw [he] at H
  simpa [I,Fin.sum_univ_succ,add_assoc] using H
theorem independentE : Independent sampleE := by
  intro v h
  have a2 := evalRow h 2 (by decide) 0 1 1 0 1 (by decide +kernel) (by decide +kernel)
  have a5 := evalRow h 5 (by decide) 1 0 0 0 0 (by decide +kernel) (by decide +kernel)
  have a13 := evalRow h 13 (by decide) 1 1 1 0 0 (by decide +kernel) (by decide +kernel)
  have a47 := evalRow h 47 (by decide) 1 1 1 1 1 (by decide +kernel) (by decide +kernel)
  have a73 := evalRow h 73 (by decide) 0 1 0 1 0 (by decide +kernel) (by decide +kernel)
  simp only [mul_zero,mul_one,zero_add,add_zero] at a2 a5 a13 a47 a73
  have solve : ∀ x0 x1 x2 x3 x4 : F, x1+x2+x4=0 → x0=0 → x0+x1+x2=0 → x0+x1+x2+x3+x4=0 → x1+x3=0 → x0=0 ∧ x1=0 ∧ x2=0 ∧ x3=0 ∧ x4=0 := by decide +kernel
  obtain ⟨h0,h1,h2,h3,h4⟩ := solve (v 0) (v 1) (v 2) (v 3) (v 4) a2 a5 a13 a47 a73
  intro i
  have cases : ∀ i : I, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by decide
  rcases cases i with rfl|rfl|rfl|rfl|rfl <;> assumption
theorem independentT : Independent sampleT := by
  intro v h
  have a2 := evalRow h 2 (by decide) 1 0 1 1 0 (by decide +kernel) (by decide +kernel)
  have a3 := evalRow h 3 (by decide) 1 1 1 0 0 (by decide +kernel) (by decide +kernel)
  have a5 := evalRow h 5 (by decide) 1 0 0 1 1 (by decide +kernel) (by decide +kernel)
  have a7 := evalRow h 7 (by decide) 0 1 1 0 1 (by decide +kernel) (by decide +kernel)
  have a13 := evalRow h 13 (by decide) 0 0 0 0 1 (by decide +kernel) (by decide +kernel)
  simp only [mul_zero,mul_one,zero_add,add_zero] at a2 a3 a5 a7 a13
  have solve : ∀ x0 x1 x2 x3 x4 : F, x0+x2+x3=0 → x0+x1+x2=0 → x0+x3+x4=0 → x1+x2+x4=0 → x4=0 → x0=0 ∧ x1=0 ∧ x2=0 ∧ x3=0 ∧ x4=0 := by decide +kernel
  obtain ⟨h0,h1,h2,h3,h4⟩ := solve (v 0) (v 1) (v 2) (v 3) (v 4) a2 a3 a5 a7 a13
  intro i
  have cases : ∀ i : I, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by decide
  rcases cases i with rfl|rfl|rfl|rfl|rfl <;> assumption
def Top (s : Sample) : Prop :=
  ∃ ns : (curve s.r ℚ).Nonsingular s.r.u 0, s.pt 4+s.pt 4=Point.some ns

theorem topE : Top sampleE := by
  have h : (curve E ℚ).Nonsingular E.u 0 := by norm_num [nonsingular_iff,equation_iff,E,curve]
  refine ⟨h,?_⟩
  let x : ℚ := 3245674849686002
  let y : ℚ := 171874625371303506531698
  have ns : (curve E ℚ).Nonsingular x y := by norm_num [nonsingular_iff,equation_iff,E,curve,x,y]
  have eq : sampleE.pt 4=Point.some ns := by
    rw [Sample.pt,Point.some.injEq]; norm_num [Sample.item,sampleE,entriesE,x,y]
  rw [eq,Point.add_self_of_Y_ne (by norm_num [negY,curve,y]),Point.some.injEq]
  norm_num [addX,addY,negAddY,slope,negY,sampleE,curve,E,x,y]

theorem topT : Top sampleT := by
  have h : (curve T ℚ).Nonsingular T.u 0 := by norm_num [nonsingular_iff,equation_iff,T,E,curve]
  refine ⟨h,?_⟩
  let x : ℚ := 872269302587040
  let y : ℚ := 10381666643412520725360
  have ns : (curve T ℚ).Nonsingular x y := by norm_num [nonsingular_iff,equation_iff,T,E,curve,x,y]
  have eq : sampleT.pt 4=Point.some ns := by
    rw [Sample.pt,Point.some.injEq]; norm_num [Sample.item,sampleT,entriesT,x,y]
  rw [eq,Point.add_self_of_Y_ne (by norm_num [negY,curve,y]),Point.some.injEq]
  norm_num [addX,addY,negAddY,slope,negY,sampleT,curve,T,E,x,y]
end
end D39

/-! ## Lower39 -/

namespace D39
open WeierstrassCurve.Affine
open scoped Classical
noncomputable section
theorem chordTop {r : Roots} {x y u v : ℚ}
    (h : (curve r ℚ).Nonsingular x y) (g : (curve r ℚ).Nonsingular u v)
    (ne : ¬(x=u ∧ y=(curve r ℚ).negY u v)) :
    let W' := curve r ℚ
    let m := W'.slope x u y v
    let d := y-m*(x-r.u)
    let X := x-r.u
    let Y := u-r.u
    let Z := W'.addX x u m-r.u
    X*Y*Z=d^2 ∧ X*Y+X*Z+Y*Z+2*m*d=((r.u-r.v:ℚ)*(r.u-r.w:ℚ)) := by
  intro W' m d X Y Z
  have hx := (equation r _ _).mp (((curve r ℚ).nonsingular_iff _ _).mp h).1
  have hu := (equation r _ _).mp (((curve r ℚ).nonsingular_iff _ _).mp g).1
  have e : X*Y+X*Z+Y*Z+2*m*d=((r.u-r.v:ℚ)*(r.u-r.w:ℚ)) := by
    by_cases he : x=u
    · subst u
      have hs : y=v := by
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hx.trans hu.symm) with H|H
        · exact H
        · exact (ne ⟨rfl,by simpa [curve,negY] using H⟩).elim
      subst v
      have hne := fun e => ne ⟨rfl,e⟩
      have h' := (eq_div_iff (sub_ne_zero.mpr hne)).mp (slope_of_Y_ne rfl hne)
      change m * _ = _ at h'
      simp only [X,Y,Z,W',curve,addX,d]
      simp only [curve,negY] at h'
      linear_combination h'
    · have hs : m*(x-u)=y-v := (eq_div_iff (sub_ne_zero.mpr he)).mp (slope_of_X_ne he)
      apply mul_left_cancel₀ (sub_ne_zero.mpr he)
      simp only [X,Y,Z,W',curve,addX,d]
      unfold cubic at hx hu
      linear_combination hx - hu + (2*y-m*(x-u)+v-y)*hs
  refine ⟨?_,e⟩
  unfold cubic at hx
  simp only [X,Y,Z,W',curve,addX,d] at e ⊢
  linear_combination (x-r.u)*e - hx

theorem twiceTop (s : Sample) (top : Top s) (P : H s.r) (hh : P+P+(P+P)=0) :
    P+P=0 ∨ P+P=s.pt 4+s.pt 4 := by
  obtain ⟨ns,et⟩ := top
  cases P with
  | zero => exact Or.inl (zero_add _)
  | @some x y h =>
    by_cases hy : y=(curve s.r ℚ).negY x y
    · exact Or.inl (Point.add_self_of_Y_eq hy)
    have hne := fun e : x=x ∧ y=(curve s.r ℚ).negY x y => hy e.2
    have hn : x ≠ s.r.u := by
      intro e
      have he := (equation _ _ _).mp (((curve s.r ℚ).nonsingular_iff _ _).mp h).1
      rw [e,cubic,sub_self,zero_mul,zero_mul] at he
      apply hy
      simp [curve,negY,sq_eq_zero_iff.mp he]
    let l := (curve s.r ℚ).slope x x y y
    let u := (curve s.r ℚ).addX x x l
    let v := (curve s.r ℚ).addY x x y l
    have hu : (s.r.u:ℚ) ≤ u := by
      have he := (chordTop h h hne).1
      apply sub_nonneg.mp
      apply nonneg_of_mul_nonneg_right _ (show 0<(x-s.r.u)*(x-s.r.u) by
        rw [←sq];exact sq_pos_of_ne_zero (sub_ne_zero.mpr hn))
      rw [he];exact sq_nonneg _
    have g : (curve s.r ℚ).Nonsingular u v := nonsingular_add h h hne
    rw [Point.add_some hne] at hh ⊢
    have hv : v=(curve s.r ℚ).negY u v := by
      by_contra he
      change Point.some g+Point.some g=0 at hh
      rw [Point.add_self_of_Y_ne he] at hh
      exact (Point.some_ne_zero _) hh
    simp only [negY,curve,zero_mul,sub_zero] at hv
    have hz : v=0 := by linear_combination hv/2
    have eq := (equation s.r u v).mp (((curve s.r ℚ).nonsingular_iff _ _).mp g).1
    rw [hz,zero_pow (by decide : 2≠0),eq_comm] at eq
    simp only [cubic,mul_eq_zero,sub_eq_zero] at eq
    right
    rw [et,Point.some.injEq]
    refine ⟨?_,hz⟩
    change u=(s.r.u:ℚ)
    have gt : (s.r.v:ℚ)<s.r.u ∧ (s.r.w:ℚ)<s.r.u := by
      rcases s.hr with he|he <;> rw [he] <;> norm_num [T,E]
    rcases eq with (he|he)|he
    · exact he
    · exact False.elim (gt.1.not_ge (he ▸ hu))
    · exact False.elim (gt.2.not_ge (he ▸ hu))

def basis4 (s : Sample) (i : Fin 4) := s.pt i.castSucc

theorem lowerFour (s : Sample) (ind : Independent s) (top : Top s) :
    LinearIndependent ℤ (basis4 s) := by
  have claim (n : ℕ) (u : I → ℤ) (b : ∀ i : Fin 4, (u i.castSucc).natAbs ≤ n)
      (e : (2:ℤ) • (∑ i, u i • s.pt i)=0) : ∀ i : Fin 4, u i.castSucc=0 := by
    induction n generalizing u with
    | zero => intro i;have := b i;omega
    | succ n ih =>
      have even := ind (fun i => (u i:F)) (by
        intro p hp
        have hh := killsTwo s.r s.hr p _ e
        rw [map_sum] at hh
        simpa only [map_zsmul,zsmul_eq_mul,s.value] using hh)
      have he (i : I) : 2*(u i/2) = u i := by
        have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd (u i) 2).mp (even i)
        norm_num at hh
        omega
      let v : I → ℤ := fun i => u i/2
      let P := ∑ i, v i • s.pt i
      have H : P+P = ∑ i, u i • s.pt i := by
        rw [←two_zsmul];unfold P v;rw [Finset.smul_sum];simp_rw [←mul_smul,he]
      have hp : P+P+(P+P)=0 := by rw [H,←two_zsmul,e]
      have bound (i : Fin 4) : (v i.castSucc).natAbs ≤ n := by
        have := b i;have := he i.castSucc; unfold v;omega
      have J : ∀ i : Fin 4, v i.castSucc=0 := by
        rcases twiceTop s top P hp with h|h
        · exact ih v bound (by rw [two_zsmul];exact h)
        let w : I → ℤ := fun i => v i - if i=4 then 1 else 0
        have ne (i : Fin 4) : i.castSucc ≠ (4:I) := by intro e;have := congrArg Fin.val e;simp at this;omega
        have eq (i : Fin 4) : w i.castSucc=v i.castSucc := by simp [w,ne i]
        have ht : (∑ i, w i • s.pt i) = P-s.pt 4 := by
          unfold w
          simp only [sub_smul,Finset.sum_sub_distrib,ite_smul,one_smul,zero_smul]
          simp [P]
        have a := ih w (fun i => by rw [eq];exact bound i) (by
          rw [ht,two_zsmul,sub_add_sub_comm,h,sub_self])
        exact fun i => (eq i).symm.trans (a i)
      intro i
      exact (he _).symm.trans (by change 2*v i.castSucc=0;rw [J i,mul_zero])
  rw [Fintype.linearIndependent_iff]
  intro u hu i
  let f : I → ℤ := Fin.snoc u 0
  have hf : ∑ j, f j • s.pt j = 0 := by
    rw [Fin.sum_univ_castSucc]
    have hl : f (Fin.last 4) = 0 := Fin.snoc_last ..
    rw [hl,zero_smul,add_zero]
    simpa only [f,Fin.snoc_castSucc,basis4] using hu
  have H := claim (∑ j, (u j).natAbs) f (fun j => by
    simp only [f,Fin.snoc_castSucc]
    exact Finset.single_le_sum (f:=fun k => (u k).natAbs)
      (fun k _ => Nat.zero_le _) (Finset.mem_univ j)) (by rw [hf,smul_zero]) i
  simpa [f] using H

theorem independentE4 : LinearIndependent ℤ (basis4 sampleE) := lowerFour sampleE independentE topE
theorem independentT4 : LinearIndependent ℤ (basis4 sampleT) := lowerFour sampleT independentT topT
#print axioms independentE4
#print axioms independentT4
end
end D39

/-! ## Transfer39 -/

namespace D39
open WeierstrassCurve.Affine
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
structure Transfer (r : Roots) where
  d : K
  nz : d ≠ 0
  a2 : W.a₂ = d^2*((curve r ℚ).a₂:K)
  a4 : W.a₄ = d^4*((curve r ℚ).a₄:K)
  a6 : W.a₆ = d^6*((curve r ℚ).a₆:K)

namespace Transfer
variable {r : Roots} (f : Transfer r)
def X (x : ℚ) := f.d^2*(x:K)
def Y (y : ℚ) := f.d^3*(y:K)
theorem line {x y : ℚ} (h : (curve r ℚ).Nonsingular x y) : W.Nonsingular (f.X x) (f.Y y) := by
  rw [←equation_iff_nonsingular_of_Δ_ne_zero ((elliptic E K (Or.inl rfl)).isUnit.ne_zero),
    equation_iff,eq1,eq3,f.a2,f.a4,f.a6]
  have e := (((curve r ℚ).nonsingular_iff _ _).mp h).1
  rw [equation_iff] at e
  have e' := congrArg (fun q : ℚ => (q:K)) e
  simp only [show (curve r ℚ).a₁=0 from rfl,show (curve r ℚ).a₃=0 from rfl] at e'
  push_cast at e'
  unfold X Y;linear_combination f.d^6*e'

theorem xinj : Function.Injective f.X := by
  intro x y e
  exact_mod_cast (mul_left_cancel₀ (pow_ne_zero 2 f.nz) e : (x:K)=(y:K))
theorem yinj : Function.Injective f.Y := by
  intro x y e
  exact_mod_cast (mul_left_cancel₀ (pow_ne_zero 3 f.nz) e : (x:K)=(y:K))
theorem neg (x y : ℚ) : f.Y ((curve r ℚ).negY x y)=W.negY (f.X x) (f.Y y) := by
  simp [negY,Y,curve,W]
theorem slopeEq (x u y v : ℚ) (ne : ¬(x=u ∧ y=(curve r ℚ).negY u v)) :
    W.slope (f.X x) (f.X u) (f.Y y) (f.Y v) = f.d*((curve r ℚ).slope x u y v:K) := by
  have hn := f.nz
  by_cases he : x=u
  · subst u
    have h : y ≠ (curve r ℚ).negY x v := fun g => ne ⟨rfl,g⟩
    have e : f.Y y ≠ W.negY (f.X x) (f.Y v) := by rw [←f.neg];exact f.yinj.ne h
    rw [slope_of_Y_ne rfl e,slope_of_Y_ne rfl h,←f.neg,eq1,f.a2,f.a4,
      show (curve r ℚ).a₁=0 from rfl]
    unfold X Y;push_cast
    rw [←mul_sub]
    have h0 : (y:K)-((curve r ℚ).negY x v:K) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h)
    field_simp
    ring
  · rw [slope_of_X_ne (f.xinj.ne he),slope_of_X_ne he]
    unfold X Y
    push_cast
    rw [←mul_sub,←mul_sub]
    have h0 : (x:K)-(u:K) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast he)
    field_simp

def fn (P : H r) : G :=
  match P with
  | .zero => 0
  | .some h => .some (f.line h)

def hom : H r →+ G := AddMonoidHom.mk' f.fn (by
  rintro (_|@⟨x,y,h⟩) (_|@⟨u,v,g⟩)
  · rfl
  · rfl
  · rfl
  by_cases e : x=u ∧ y=(curve r ℚ).negY u v
  · rw [Point.add_of_Y_eq e.1 e.2]
    change 0=Point.some (f.line h)+Point.some (f.line g)
    rw [Point.add_of_Y_eq (congrArg f.X e.1) ((congrArg f.Y e.2).trans (f.neg u v))]
  have e' : ¬(f.X x=f.X u ∧ f.Y y=W.negY (f.X u) (f.Y v)) :=
    fun H => e ⟨f.xinj H.1,f.yinj (H.2.trans (f.neg u v).symm)⟩
  rw [Point.add_some e]
  simp only [fn]
  rw [Point.add_some e',Point.some.injEq,f.slopeEq x u y v e]
  simp only [addY,negAddY,negY,addX,eq1,eq3,f.a2,
    show (curve r ℚ).a₁=0 from rfl,show (curve r ℚ).a₃=0 from rfl,X,Y]
  push_cast
  constructor <;> ring)

theorem inj : Function.Injective f.hom := by
  apply (injective_iff_map_eq_zero f.hom).mpr
  rintro (_|h) he
  · rfl
  exact (Point.some_ne_zero (f.line h) he).elim
end Transfer

def base : Transfer E := ⟨1,one_ne_zero,by norm_num [W,curve,E],by norm_num [W,curve,E],
  by norm_num [W,curve,E]⟩
def twist : Transfer T := ⟨iK,by intro h;have := iK_sq;rw [h] at this;norm_num at this,
  by rw [iK_sq];norm_num [W,curve,E,T],
  by rw [show iK^4=(iK^2)^2 by ring,iK_sq];norm_num [W,curve,E,T],
  by rw [show iK^6=(iK^2)^3 by ring,iK_sq];norm_num [W,curve,E,T]⟩

theorem crossZero (P : H E) (Q : H T) (e : base.hom P=twist.hom Q) :
    P+P=0 ∧ Q+Q=0 := by
  suffices h : P+P=0 from ⟨h,twist.inj (by rw [map_add,←e,←map_add,h,map_zero,map_zero])⟩
  cases P with
  | zero => exact zero_add _
  | @some x y h =>
    cases Q with
    | zero => exact (Point.some_ne_zero (base.line h) e).elim
    | @some u v g =>
      have ey := (Point.some.inj (show Point.some (base.line h)=Point.some (twist.line g) from e)).2
      change (1:K)^3*(y:K)=iK^3*(v:K) at ey
      rw [one_pow,one_mul,pow_succ,iK_sq] at ey
      have he := congrArg (fun a : K => (a:ℂ).re) ey
      simp [iK] at he
      have hy : y=0 := by exact_mod_cast he
      exact Point.add_self_of_Y_eq (by simp [curve,negY,hy])
end
end D39

/-! ## Eight39 -/

namespace D39
noncomputable section
def points8 : Fin 4 ⊕ Fin 4 → G := Sum.elim (fun i => base.hom (basis4 sampleE i))
  (fun i => twist.hom (basis4 sampleT i))
theorem free8 : LinearIndependent ℤ points8 := by
  rw [Fintype.linearIndependent_iff]
  intro u hu
  rw [Fintype.sum_sum_type] at hu
  let X := ∑ i : Fin 4,u (.inl i) • basis4 sampleE i
  let Y := ∑ i : Fin 4,u (.inr i) • basis4 sampleT i
  have h : base.hom X+twist.hom Y=0 := by
    simp only [X,Y,map_sum,map_zsmul]
    exact hu
  obtain ⟨hx,hy⟩ := crossZero X (-Y) (by rw [map_neg];exact eq_neg_of_add_eq_zero_left h)
  have hy' : Y+Y=0 := by rwa [←neg_add,neg_eq_zero] at hy
  rintro (i|i)
  · have k := Fintype.linearIndependent_iff.mp independentE4 (fun j => 2*u (.inl j))
      (by simp only [mul_smul,Finset.sum_add_distrib,two_zsmul];exact hx) i
    omega
  · have k := Fintype.linearIndependent_iff.mp independentT4 (fun j => 2*u (.inr j))
      (by simp only [mul_smul,Finset.sum_add_distrib,two_zsmul];exact hy') i
    omega

theorem rankLower : (8:Cardinal) ≤ Module.rank ℤ G := by
  have h := free8.cardinal_le_rank
  simpa [Cardinal.mk_fintype] using h

theorem answer39 : triple a b c ∧ (curve E K).IsElliptic ∧
    (∀ x y : ℚ, (curve E ℚ).Equation (αx*x+shift) (αy*y) ↔
        y^2=(a*x+1)*(b*x+1)*(c*x+1)) ∧
    Nonempty (tors ≃+ Four) ∧ 6 < Module.rank ℤ G :=
  ⟨witness,elliptic E K (Or.inl rfl),induced,torsionDone,
    lt_of_lt_of_le (by norm_num : (6:Cardinal)<8) rankLower⟩
#print axioms free8
#print axioms rankLower
#print axioms answer39
#check answer39
end
end D39

/-! ## Answer39 -/

namespace D39
open WeierstrassCurve.Affine
noncomputable section

theorem inducedField {L : Type} [Field L] [CharZero L] (x y : L) :
    (curve E L).Equation ((αx:L)*x+shift) ((αy:L)*y) ↔
    y^2=((a:L)*x+1)*((b:L)*x+1)*((c:L)*x+1) := by
  have hx : (αx:L)=((scale:L))^2*(a*b*c:L) := by simp [αx]
  have hy : (αy:L)=(scale:L)^3*(a*b*c:L) := by simp [αy]
  have h₀ : (shift:L)-E.u = (scale:L)^2*(a*b:L) := by
    exact_mod_cast (show shift-E.u=scale^2*(a*b) by norm_num [shift,a,b])
  have h₁ : (shift:L)-E.v = (scale:L)^2*(b*c:L) := by
    exact_mod_cast (show shift-E.v=scale^2*(b*c) by norm_num [shift,scale,b,c,E])
  have h₂ : (shift:L)-E.w = (scale:L)^2*(a*c:L) := by
    exact_mod_cast (show shift-E.w=scale^2*(a*c) by norm_num [shift,scale,a,c,E])
  have hn : (αy:L) ≠ 0 := by exact_mod_cast (show αy ≠ 0 by norm_num [αy,scale,a,b,c])
  let z := (αx:L)*x+shift
  have e : (curve E L).Equation z (αy*y) ↔ (αy*y)^2=(z-E.u)*(z-E.v)*(z-E.w) := by
    rw [equation_iff]
    simp only [curve];ring_nf
  rw [e,show (z-E.u)*(z-E.v)*(z-E.w) =
    (αy:L)^2*(((a:L)*x+1)*(b*x+1)*(c*x+1)) by
      unfold z; rw [add_sub_assoc,add_sub_assoc,add_sub_assoc,h₀,h₁,h₂,hx,hy];ring,
      mul_pow,mul_right_inj' (pow_ne_zero 2 hn)]

theorem dujella39 : triple a b c ∧ (curve E K).IsElliptic ∧
    (αx:K) ≠ 0 ∧ (αy:K) ≠ 0 ∧
    (∀ x y : K, (curve E K).Equation (αx*x+shift) (αy*y) ↔
        y^2=(a*x+1)*(b*x+1)*(c*x+1)) ∧
    Nonempty (tors ≃+ (ZMod 4 × ZMod 4)) ∧ 8 ≤ Module.rank ℤ (MW E K) :=
  ⟨witness,elliptic E K (Or.inl rfl),
    by exact_mod_cast (show αx ≠ 0 by norm_num [αx,scale,a,b,c]),
    by exact_mod_cast (show αy ≠ 0 by norm_num [αy,scale,a,b,c]),
    inducedField,torsionDone,rankLower⟩
#print axioms dujella39
#check dujella39
end
end D39

/-! ## Conj39 -/

namespace D39
open WeierstrassCurve.Affine
open scoped Classical ComplexConjugate
noncomputable section
set_option maxHeartbeats 1600000
theorem parts (z : K) : ∃ a b : ℚ, (z:ℂ).re=a ∧ (z:ℂ).im=b := by
  obtain ⟨z,hz⟩ := z
  change ∃ a b : ℚ, z.re=a ∧ z.im=b
  induction hz using IntermediateField.adjoin_induction with
  | mem x h =>
    obtain rfl := Set.mem_singleton_iff.mp h
    exact ⟨0,1,by simp⟩
  | algebraMap r => exact ⟨r,0,by simp⟩
  | add x y _ _ h g =>
    obtain ⟨a,b,ha,hb⟩ := h
    obtain ⟨c,d,hc,hd⟩ := g
    exact ⟨a+c,b+d,by simp [ha,hb,hc,hd]⟩
  | mul x y _ _ h g =>
    obtain ⟨a,b,ha,hb⟩ := h
    obtain ⟨c,d,hc,hd⟩ := g
    exact ⟨a*c-b*d,a*d+b*c,by simp [ha,hb,hc,hd]⟩
  | inv x _ h =>
    obtain ⟨a,b,ha,hb⟩ := h
    exact ⟨a/(a*a+b*b),-b/(a*a+b*b),by simp [Complex.inv_re,Complex.inv_im,Complex.normSq_apply,ha,hb]⟩

def sigma : K →+* K where
  toFun x := ⟨conj (x:ℂ), by
    obtain ⟨a,b,ha,hb⟩ := parts x
    have e : conj (x:ℂ)=((a:K)-(b:K)*iK:K) := by
      apply Complex.ext <;> simp [iK,ha,hb]
    rw [e]; exact Subtype.property _⟩
  map_zero' := Subtype.ext (map_zero (starRingEnd ℂ))
  map_one' := Subtype.ext (map_one (starRingEnd ℂ))
  map_add' _ _ := Subtype.ext (map_add (starRingEnd ℂ) _ _)
  map_mul' _ _ := Subtype.ext (map_mul (starRingEnd ℂ) _ _)

theorem sigma2 (x : K) : sigma (sigma x) = x := Subtype.ext (Complex.conj_conj _)
theorem realK {x : K} (h : sigma x=x) : ∃ a : ℚ, x=(a:K) := by
  obtain ⟨a,b,ha,hb⟩ := parts x
  have e := congrArg (fun z : K => (z:ℂ).im) h
  change (conj (x:ℂ)).im=(x:ℂ).im at e
  rw [Complex.conj_im] at e
  refine ⟨a,Subtype.ext (Complex.ext ?_ ?_)⟩
  · simpa using ha
  · simp;linarith
theorem imagK {x : K} (h : sigma x= -x) : ∃ b : ℚ, x=iK^3*(b:K) := by
  obtain ⟨a,b,ha,hb⟩ := parts x
  have e := congrArg (fun z : K => (z:ℂ).re) h
  change (conj (x:ℂ)).re=(-(x:ℂ)).re at e
  rw [Complex.conj_re,Complex.neg_re] at e
  refine ⟨-b,?_⟩
  rw [pow_succ,iK_sq]
  apply Subtype.ext; apply Complex.ext <;> simp [iK,hb]
  linarith

theorem sigLine {x y : K} (h : W.Nonsingular x y) : W.Nonsingular (sigma x) (sigma y) := by
  rw [←equation_iff_nonsingular_of_Δ_ne_zero (elliptic E K (Or.inl rfl)).isUnit.ne_zero,equation_iff]
  have e := ((W.nonsingular_iff _ _).mp h).1
  rw [equation_iff] at e
  simpa [W,curve] using congrArg sigma e

def sigPoint : G → G
  | .zero => 0
  | .some h => .some (sigLine h)
theorem sigSlope (x u y v : K) (ne : ¬(x=u ∧ y=W.negY u v)) :
    W.slope (sigma x) (sigma u) (sigma y) (sigma v)=sigma (W.slope x u y v) := by
  by_cases he : x=u
  · subst u
    have h : y ≠ W.negY x v := fun g => ne ⟨rfl,g⟩
    have h' := sigma.injective.ne h
    have e : sigma y ≠ W.negY (sigma x) (sigma v) := by simpa [W,curve,negY] using h'
    rw [slope_of_Y_ne rfl e,slope_of_Y_ne rfl h];simp [negY,W,curve,map_ofNat]
  · rw [slope_of_X_ne (sigma.injective.ne he),slope_of_X_ne he];simp

def sig : G →+ G := AddMonoidHom.mk' sigPoint (by
  rintro (_|@⟨x,y,h⟩) (_|@⟨u,v,g⟩)
  · rfl
  · rfl
  · rfl
  have en : sigma (W.negY u v)=W.negY (sigma u) (sigma v) := by simp [W,curve,negY]
  by_cases e : x=u ∧ y=W.negY u v
  · rw [Point.add_of_Y_eq e.1 e.2]
    change 0=Point.some (sigLine h)+Point.some (sigLine g)
    rw [Point.add_of_Y_eq (congrArg sigma e.1) ((congrArg sigma e.2).trans en)]
  have e' : ¬(sigma x=sigma u ∧ sigma y=W.negY (sigma u) (sigma v)) :=
    fun H => e ⟨sigma.injective H.1,sigma.injective (H.2.trans en.symm)⟩
  rw [Point.add_some e]
  simp only [sigPoint]
  rw [Point.add_some e',Point.some.injEq,sigSlope x u y v e]
  simp [addY,negAddY,negY,addX,W,curve])

theorem sig2 (P : G) : sig (sig P)=P := by
  cases P with
  | zero => rfl
  | some h =>
    change Point.some (sigLine (sigLine h))=Point.some h
    rw [Point.some.injEq];exact ⟨sigma2 _,sigma2 _⟩
end
end D39

/-! ## Split39 -/

namespace D39
open WeierstrassCurve.Affine
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000

theorem preimage {r : Roots} (f : Transfer r) (hr : r=E ∨ r=T)
    {x y : K} (h : W.Nonsingular x y) {a b : ℚ} (ex : x=f.X a) (ey : y=f.Y b) :
    ∃ P : H r, f.hom P=Point.some h := by
  subst x;subst y
  have H : (curve r ℚ).Nonsingular a b := by
    rw [←equation_iff_nonsingular_of_Δ_ne_zero (elliptic r ℚ hr).isUnit.ne_zero,equation_iff]
    have e := ((W.nonsingular_iff _ _).mp h).1
    rw [equation_iff,eq1,eq3,f.a2,f.a4,f.a6] at e
    simp only [show (curve r ℚ).a₁=0 from rfl,show (curve r ℚ).a₃=0 from rfl,zero_mul,add_zero]
    apply (Rat.cast_injective (α:=K))
    push_cast
    apply mul_left_cancel₀ (pow_ne_zero 6 f.nz)
    unfold Transfer.X Transfer.Y at e
    linear_combination e
  exact ⟨.some H,rfl⟩

theorem fixedPart (P : G) (hp : sig P=P) : ∃ X, base.hom X=P := by
  cases P with
  | zero => exact ⟨0,rfl⟩
  | @some x y h =>
    obtain ⟨e,g⟩ := Point.some.inj (show Point.some (sigLine h)=Point.some h from hp)
    obtain ⟨a,ha⟩ := realK e
    obtain ⟨b,hb⟩ := realK g
    exact preimage base (Or.inl rfl) h (a:=a) (b:=b) (by simp [base,Transfer.X,ha])
      (by simp [base,Transfer.Y,hb])

theorem skewPart (P : G) (hp : sig P= -P) : ∃ Y, twist.hom Y=P := by
  cases P with
  | zero => exact ⟨0,rfl⟩
  | @some x y h =>
    change Point.some (sigLine h)= -Point.some h at hp
    rw [Point.neg_some,Point.some.injEq] at hp
    obtain ⟨a,ha⟩ := realK hp.1
    obtain ⟨b,hb⟩ := imagK (show sigma y= -y by simpa [W,curve,negY] using hp.2)
    exact preimage twist (Or.inr rfl) h (a:= -a) (b:=b) (by simp [twist,Transfer.X,ha,iK_sq]) hb

theorem splitDouble (P : G) : ∃ X Y, P+P=base.hom X+twist.hom Y := by
  obtain ⟨X,hX⟩ := fixedPart (P+sig P) (by rw [map_add,sig2,add_comm])
  obtain ⟨Y,hY⟩ := skewPart (P-sig P) (by rw [map_sub,sig2,neg_sub])
  exact ⟨X,Y,by rw [hX,hY];abel⟩
#print axioms splitDouble
end
end D39

/-! ## Rank39 -/

namespace D39
noncomputable section
def lat := Submodule.span ℤ (Set.range points8)

end
end D39

/-! ## KernelA -/

namespace D39
namespace Des
set_option maxHeartbeats 1800000

theorem extract (n : ℤ) (hn : 0<n) : ∃ a b : ℤ, 0<a ∧ Squarefree a ∧ n=a*b^2 := by
  suffices H : ∀ N : ℕ, ∀ n : ℤ, 0<n → n≤N → ∃ a b : ℤ, 0<a ∧ Squarefree a ∧ n=a*b^2 from
    H n.toNat n hn (by omega)
  intro N
  induction N with
  | zero => intros;omega
  | succ N ih =>
    intro k hk h
    by_cases sf : Squarefree k
    · exact ⟨k,1,hk,sf,by ring⟩
    unfold Squarefree at sf
    push_neg at sf
    obtain ⟨p,⟨v,e⟩,nu⟩ := sf
    rw [Int.isUnit_iff] at nu
    have vp : 0<v := pos_of_mul_pos_right (e ▸ hk : 0<p*p*v) (mul_self_nonneg _)
    have pn : p≠0 := by intro E;rw [E] at e;norm_num at e;omega
    have p2 : 1<p*p := by rcases (show p≤ -2 ∨ 2≤p by omega) with l|l <;> nlinarith
    have hv : v<k := by linarith only [mul_lt_mul_of_pos_right p2 vp,e]
    obtain ⟨a,b,ha,sa,eb⟩ := ih v vp (by omega)
    exact ⟨a,b*p,ha,sa,by rw [e,eb];ring⟩

theorem intRoot {q : ℚ} {n : ℤ} (h : q^2=(n:ℚ)) : ∃ v : ℤ, n=v^2 := by
  have e := congrArg Rat.den h
  rw [Rat.den_pow,Rat.den_intCast] at e
  have e1 : q.den=1 := by nlinarith [q.den_pos]
  rw [←(Rat.den_eq_one_iff q).mp e1] at h
  exact ⟨q.num,by exact_mod_cast h.symm⟩

theorem cancel {a b t z : ℤ} (ha : 0<a) (sf : Squarefree a) (ht : t ≠ 0)
    (e : a*t^2*b=z^2) : ∃ y : ℤ,b=a*y^2 := by
  have h : a*t^2*b = z^2 := e
  have k : (z:ℚ)^2=(a:ℚ)*t^2*b := by exact_mod_cast h.symm
  have nt : (t:ℚ)≠0 := by exact_mod_cast ht
  obtain ⟨v,hv⟩ := intRoot (q:=(z:ℚ)/t) (n:=a*b) (by push_cast;field_simp;linear_combination k)
  have dv : a ∣ v := (sf.dvd_pow_iff_dvd (by decide : 2≠0)).mp (by rw [←hv];exact dvd_mul_right _ _)
  obtain ⟨w,rfl⟩ := dv
  exact ⟨w,mul_left_cancel₀ ha.ne' (by linear_combination hv)⟩

theorem cpShift {n d : ℤ} (co : IsCoprime n d) (u : ℤ) : IsCoprime (n-u*d) d := by
  obtain ⟨a,b,e⟩ := co
  exact ⟨a,b+a*u,by linear_combination e⟩

structure Rep (n d u v w a : ℤ) : Prop where
  pos : 0<a
  sf : Squarefree a
  eq : ∃ t : ℤ, (n-u*d)*d=a*t^2
  alt : ∃ y : ℤ, (n-v*d)*(n-w*d)=a*y^2

theorem mkRep {n d u v w z : ℤ} (hd : 0<d) (hx : 0<n-u*d)
    (e : (n-u*d)*(n-v*d)*(n-w*d)*d=z^2) : ∃ a, Rep n d u v w a := by
  obtain ⟨a,t,ha,sf,et⟩ := extract _ (mul_pos hx hd)
  have ht : t≠0 := by intro h;rw [h] at et;linarith only [et,mul_pos hx hd]
  exact ⟨a,ha,sf,⟨t,et⟩,cancel ha sf ht (z:=z) (by rw [←et];linear_combination e)⟩

theorem Rep.supported {n d u v w a : ℤ} (h : Rep n d u v w a) (co : IsCoprime n d) :
    a ∣ (u-v)*(u-w) := by
  obtain ⟨t,et⟩ := h.eq
  obtain ⟨y,ey⟩ := h.alt
  have hd := ((cpShift co v).mul_left (cpShift co w)).of_isCoprime_of_dvd_left
    (show a ∣ (n-v*d)*(n-w*d) from ⟨_,ey⟩)
  have hu := hd.dvd_of_dvd_mul_right (show a ∣ (n-u*d)*d from ⟨_,et⟩)
  apply (hd.mul_right hd).dvd_of_dvd_mul_right
  obtain ⟨l,el⟩ := hu
  refine ⟨y^2-l*(n+(u-v-w)*d),?_⟩
  linear_combination ey - (n+(u-v-w)*d)*el

def qr (p : ℕ) (a : ℤ) : Bool := (a % p)^((p-1)/2) % p == 1

theorem qrOfSq {p : ℕ} [Fact p.Prime] (odd : 2*((p-1)/2)=p-1)
    {a : ℤ} {x y : ZMod p} (hx : x≠0) (e : x^2=(a:ZMod p)*y^2) : qr p a=true := by
  have hy : y≠0 := by intro h;rw [h] at e;simp [hx] at e
  have E : ((a:ZMod p))^((p-1)/2)=1 := by
    rw [←(div_eq_iff (pow_ne_zero _ hy)).mpr e,←div_pow,←pow_mul,odd]
    exact ZMod.pow_card_sub_one_eq_one (div_ne_zero hx hy)
  unfold qr;rw [beq_iff_eq]
  have h1 := (Fact.out : Nat.Prime p).one_lt
  have h2 : (1:ℤ) % p=1 := Int.emod_eq_of_lt (by decide) (by omega)
  rw [←h2,←ZMod.intCast_eq_intCast_iff',Int.cast_one,Int.cast_pow,show ((a % p:ℤ):ZMod p)=(a:ZMod p) from (ZMod.intCast_eq_intCast_iff' ..).mpr (Int.emod_emod _ _)]
  exact E
end Des
end D39

/-! ## KernelB -/

namespace D39.Des
set_option maxHeartbeats 2200000
theorem Rep.checkQR {n d u v w a : ℤ} (h : Rep n d u v w a) (co : IsCoprime n d)
    (p : ℕ) (b : ℤ) (ok : p.Prime ∧ 2*((p-1)/2)=p-1 ∧ v%p=w%p ∧
    (v-u)%p=b^2%p ∧ b%p≠0) : qr p a=true := by
  letI : Fact p.Prime := ⟨ok.1⟩
  obtain ⟨_,odd,hv,hb,h0⟩ := ok
  have E := (ZMod.intCast_eq_intCast_iff' ..).mpr hv
  have B := (ZMod.intCast_eq_intCast_iff' ..).mpr hb
  push_cast at B
  have bn : (b:ZMod p)≠0 := by
    intro e; exact h0 (Int.emod_eq_zero_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp e))
  by_cases H : (n:ZMod p)-v*d=0
  · obtain ⟨t,ht⟩ := h.eq
    have T := congrArg (fun k : ℤ => (k:ZMod p)) ht
    push_cast at T
    have dn : (d:ZMod p)≠0 := by
      intro e
      rw [e,mul_zero,sub_zero] at H
      obtain ⟨i,j,hij⟩ := co
      have z := congrArg (fun k : ℤ => (k:ZMod p)) hij
      push_cast at z
      simp [e,H] at z
    apply qrOfSq odd (mul_ne_zero bn dn) (y:=(t:ZMod p))
    rw [←T,mul_pow,←B,sub_eq_zero.mp H]
    ring
  · obtain ⟨t,ht⟩ := h.alt
    have T := congrArg (fun k : ℤ => (k:ZMod p)) ht
    push_cast at T
    apply qrOfSq odd H (y:=(t:ZMod p))
    rw [←T,E,sq]

def prods : List ℤ → List ℤ
  | [] => [1]
  | p::ps => let l := prods ps; l ++ l.map (p*·)

theorem memProds {a : ℤ} (ha : 0<a) (L : List ℤ) (ok : ∀ p ∈ L,0<p ∧ Prime p)
    (dv : a ∣ L.prod) : a ∈ prods L := by
  induction L generalizing a with
  | nil => simpa [prods] using Int.eq_one_of_dvd_one ha.le (by simpa using dv : a ∣ 1)
  | cons p ps ih =>
    obtain ⟨hp,h⟩ := ok p (by simp)
    have ih' := fun {x : ℤ} (hx : 0<x) => ih hx (fun t ht => ok t (by simp [ht]))
    rw [List.prod_cons] at dv
    rw [prods,List.mem_append,List.mem_map]
    obtain ⟨d,e⟩ := dv
    rcases h.dvd_or_dvd (show p∣a*d by rw [←e];exact dvd_mul_right ..) with H|H
    · obtain ⟨k,rfl⟩ := H
      have E : ps.prod=k*d := mul_left_cancel₀ hp.ne' (by linear_combination e)
      exact Or.inr ⟨k,ih' (pos_of_mul_pos_right ha hp.le) ⟨d,E⟩,rfl⟩
    · obtain ⟨k,rfl⟩ := H
      exact Or.inl (ih' ha ⟨k,mul_left_cancel₀ hp.ne' (by linear_combination e)⟩)

theorem repPrimes {n d u v w a : ℤ} (h : Rep n d u v w a) (co : IsCoprime n d) (L : List ℤ)
    (ok : L.all (fun p => decide (0<p ∧ p.natAbs.Prime)) = true)
    (dvd : (u-v)*(u-w) ∣ L.prod^32) : a ∈ prods L := by
  apply memProds h.pos L
  · simpa [List.all_eq_true,Int.prime_iff_natAbs_prime] using ok
  exact (h.sf.dvd_pow_iff_dvd (by decide : 32≠0)).mp ((h.supported co).trans dvd)

theorem repSkip {n d u v w a : ℤ} (h : Rep n d u v w a) (hd : 0<d) (hx : 0<n-u*d)
    (p : ℕ) (hp : p.Prime) (e : par p ((n:ℚ)/d-u)=0) : a % p ≠0 := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨t,ht⟩ := h.eq
  have td : (d:ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  have tn : t≠0 := by intro Z;rw [Z] at ht;linarith only [ht,mul_pos hx hd]
  have H : (n:ℚ)/d-u=(a:ℚ)*(t/d:ℚ)^2 := by
    have A : ((n:ℚ)-u*d)*d=a*(t:ℚ)^2 := by exact_mod_cast ht
    field_simp;linear_combination A
  have ns : ¬(p:ℤ)^2 ∣ a := by
    intro dv
    rw [sq] at dv
    have un := h.sf _ dv
    have := hp.one_lt
    rcases Int.isUnit_iff.mp un with he|he <;> omega
  rw [H,parMul p (by exact_mod_cast h.pos.ne') (pow_ne_zero _ (div_ne_zero (by exact_mod_cast tn) td)),
    parSq,add_zero,parInt a p ns] at e
  intro z
  rw [digit,if_pos (Int.dvd_of_emod_eq_zero z)] at e
  exact one_ne_zero e
end D39.Des

/-! ## Even39 -/

namespace D39.Des
set_option maxHeartbeats 1500000
theorem even4 {x : ℤ} (h : 2*(x:ZMod 4)=0) : 2 ∣ x := by
  have e := (ZMod.intCast_zmod_eq_zero_iff_dvd (2*x) 4).mp (by push_cast;exact h)
  norm_num at e
  omega

theorem descend4 {z y t : ℤ} (e : 13899*z^2-2808501*y^2=(2*t)^2) :
    ∃ a b : ℤ, 13899*a^2-2808501*b^2=t^2 := by
  have E := congrArg (fun n : ℤ => (n:ZMod 4)) e
  push_cast at E
  have M : ∀ z y t : ZMod 4, 13899*z^2-2808501*y^2=(2*t)^2 → 2*z=0 ∧ 2*y=0 := by decide +kernel
  obtain ⟨A,B⟩ := M _ _ _ E
  obtain ⟨a,rfl⟩ := even4 A
  obtain ⟨b,rfl⟩ := even4 B
  exact ⟨a,b,by linarith only [e]⟩

theorem eliminateE {n d : ℤ} (co : IsCoprime n d)
    (X : Rep n d E.u E.v E.w 4337261711)
    (Y : Rep n d E.v E.w E.u 2808501)
    (Z : Rep n d E.w E.u E.v 13899) : False := by
  obtain ⟨x,ex⟩ := X.alt
  obtain ⟨y,ey⟩ := Y.eq
  obtain ⟨z,ez⟩ := Z.eq
  have e : 13899*z^2-2808501*y^2=(2*(2*(2*(2*(298935*d)))))^2 := by
    unfold E at ez ey
    norm_num at ez ey
    linear_combination ey-ez
  obtain ⟨a,b,ea⟩ := descend4 e
  obtain ⟨i,j,ei⟩ := descend4 ea
  obtain ⟨k,l,ek⟩ := descend4 ei
  obtain ⟨r,s,er⟩ := descend4 ek
  have H := congrArg (fun z : ℤ => (z:ZMod 4)) er
  push_cast at H
  have M : ∀ a b t : ZMod 4, 13899*a^2-2808501*b^2=(298935*t)^2 → 2*t=0 := by decide +kernel
  have hd := even4 (M _ _ _ H)
  have J := congrArg (fun z : ℤ => (z:ZMod 4)) ex
  push_cast at J
  have K : ∀ n d x : ZMod 4, (n-E.v*d)*(n-E.w*d)=4337261711*x^2 → 2*n=0 := by decide +kernel
  have hn := even4 (K _ _ _ J)
  have h := co.isUnit_of_dvd' hn hd
  norm_num [Int.isUnit_iff] at h
end D39.Des

/-! ## KernelC -/

namespace D39.Des
set_option maxHeartbeats 1800000
theorem tripleSq {n d u v w a b c : ℤ} (X : Rep n d u v w a)
    (Y : Rep n d v w u b) (Z : Rep n d w u v c) (hd : 0<d) (hy : 0<n-v*d) (hz : 0<n-w*d) :
    ∃ r : ℤ,a*b*c=r^2 := by
  obtain ⟨y,ey⟩ := Y.eq
  obtain ⟨z,ez⟩ := Z.eq
  obtain ⟨x,ex⟩ := X.alt
  have ym : y≠0 := by intro e;rw [e] at ey;linarith only [ey,mul_pos hy hd]
  have zm : z≠0 := by intro e;rw [e] at ez;linarith only [ez,mul_pos hz hd]
  have E : (a*x*d)^2=(a*b*c)*(y*z)^2 := by
    linear_combination -a*d^2*ex + a*(n-w*d)*d*ey + a*b*y^2*ez
  have e : ((a:ℚ)*x*d)^2= (a*b*c:ℚ)*(y*z:ℚ)^2 := by exact_mod_cast E
  have nn : (y*z:ℚ)≠0 := by exact_mod_cast mul_ne_zero ym zm
  apply intRoot (q:=((a:ℚ)*x*d)/(y*z:ℚ))
  rw [div_pow,e,mul_div_cancel_right₀ _ (pow_ne_zero 2 nn)]
  push_cast;rfl

theorem forced {a b z : ℤ} (ha : 0<a) (sf : Squarefree a) (h : a*b=z^2) : a ∣ b := by
  obtain ⟨w,e⟩ := cancel ha sf one_ne_zero (z:=z) (by simpa using h)
  exact ⟨_,e⟩

def test (a b c : ℤ) := (b*c % a == 0) && (a*c % b == 0) && (a*b % c == 0)
theorem testSq {a b c : ℤ} (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (sa : Squarefree a) (sb : Squarefree b) (sc : Squarefree c)
    (h : ∃ z : ℤ,a*b*c=z^2) : test a b c=true := by
  obtain ⟨z,hz⟩ := h
  simp only [test,Bool.and_eq_true,beq_iff_eq]
  exact ⟨⟨Int.emod_eq_zero_of_dvd (forced ha sa (z:=z) (by linear_combination hz)),
    Int.emod_eq_zero_of_dvd (forced hb sb (z:=z) (by linear_combination hz))⟩,
    Int.emod_eq_zero_of_dvd (forced hc sc (z:=z) (by linear_combination hz))⟩

def goodTriple (a b c : ℤ) :=
  (a==1 && b==1 && c==1) || (a==4337261711 && b==2808501 && c==13899)
def pass (as bs cs : List ℤ) : Bool :=
  as.all fun a => bs.all fun b => cs.all fun c => !(test a b c) || goodTriple a b c
theorem checked {a b c : ℤ} {xs ys zs : List ℤ} (ha : a∈xs) (hb : b∈ys) (hc : c∈zs)
    (ok : pass xs ys zs=true) (sq : test a b c=true) :
    (a=1 ∧ b=1 ∧ c=1) ∨ (a=4337261711 ∧ b=2808501 ∧ c=13899) := by
  have e := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp ok a ha) b hb) c hc
  simpa [sq,goodTriple,and_assoc] using e
end D39.Des

/-! ## Finite39 -/

namespace D39.Des
set_option maxHeartbeats 5000000
set_option maxRecDepth 4000

def probesE : I → ℕ := ![2, 5, 13, 47, 73]
theorem primeE : ∀ i : I, (probesE i).Prime := by decide +kernel
def supE0 : List ℤ := [41, 47, 61, 103, 113, 149, 233]
def candE0 := (prods supE0).filter fun a => qr 5 a && qr 13 a && qr 73 a
theorem listE0 {n d a : ℤ} (co : IsCoprime n d) (h : Rep n d E.u E.v E.w a)
     : a ∈ candE0 := by
  refine List.mem_filter.mpr ⟨repPrimes h co supE0 (by decide +kernel) (by decide +kernel),?_⟩
  have e5 := h.checkQR co 5 2 (by decide +kernel)
  have e13 := h.checkQR co 13 2 (by decide +kernel)
  have e73 := h.checkQR co 73 18 (by decide +kernel)
  simp [e5, e13, e73]
def supE1 : List ℤ := [2, 3, 5, 7, 13, 47, 61, 73, 103, 149]
def candE1 := (prods supE1).filter fun a => (a % 2 != 0) && (a % 5 != 0) && (a % 13 != 0) && (a % 47 != 0) && (a % 73 != 0) && qr 41 a && qr 113 a && qr 233 a
theorem listE1 {n d a : ℤ} (co : IsCoprime n d) (h : Rep n d E.v E.w E.u a)
    (hd : 0<d) (hx : 0<n-E.v*d) (kill : ∀ i, par (probesE i) ((n:ℚ)/d-E.v)=0) : a ∈ candE1 := by
  refine List.mem_filter.mpr ⟨repPrimes h co supE1 (by decide +kernel) (by decide +kernel),?_⟩
  have n2 := repSkip h hd hx 2 (by decide) (kill 0)
  have n5 := repSkip h hd hx 5 (by decide) (kill 1)
  have n13 := repSkip h hd hx 13 (by decide) (kill 2)
  have n47 := repSkip h hd hx 47 (by decide) (kill 3)
  have n73 := repSkip h hd hx 73 (by decide) (kill 4)
  have e41 := h.checkQR co 41 2 (by decide +kernel)
  have e113 := h.checkQR co 113 22 (by decide +kernel)
  have e233 := h.checkQR co 233 104 (by decide +kernel)
  simp [e41, e113, e233];omega
def supE2 : List ℤ := [2, 3, 5, 7, 13, 41, 73, 113, 233]
def candE2 := (prods supE2).filter fun a => qr 47 a && qr 61 a && qr 103 a && qr 149 a
theorem listE2 {n d a : ℤ} (co : IsCoprime n d) (h : Rep n d E.w E.u E.v a)
     : a ∈ candE2 := by
  refine List.mem_filter.mpr ⟨repPrimes h co supE2 (by decide +kernel) (by decide +kernel),?_⟩
  have e47 := h.checkQR co 47 5 (by decide +kernel)
  have e61 := h.checkQR co 61 11 (by decide +kernel)
  have e103 := h.checkQR co 103 51 (by decide +kernel)
  have e149 := h.checkQR co 149 60 (by decide +kernel)
  simp [e47, e61, e103, e149]
theorem passE : pass candE0 candE1 candE2=true := by decide +kernel
def probesT : I → ℕ := ![2, 3, 5, 7, 13]
theorem primeT : ∀ i : I, (probesT i).Prime := by decide +kernel
def supT0 : List ℤ := [2, 3, 5, 7, 13, 41, 73, 113, 233]
def candT0 := (prods supT0).filter fun a => qr 61 a && qr 149 a
theorem listT0 {n d a : ℤ} (co : IsCoprime n d) (h : Rep n d T.u T.v T.w a)
     : a ∈ candT0 := by
  refine List.mem_filter.mpr ⟨repPrimes h co supT0 (by decide +kernel) (by decide +kernel),?_⟩
  have e61 := h.checkQR co 61 1 (by decide +kernel)
  have e149 := h.checkQR co 149 42 (by decide +kernel)
  simp [e61, e149]
def supT1 : List ℤ := [2, 3, 5, 7, 13, 47, 61, 73, 103, 149]
def candT1 := (prods supT1).filter fun a => (a % 2 != 0) && (a % 3 != 0) && (a % 5 != 0) && (a % 7 != 0) && (a % 13 != 0) && qr 41 a && qr 113 a && qr 233 a
theorem listT1 {n d a : ℤ} (co : IsCoprime n d) (h : Rep n d T.v T.w T.u a)
    (hd : 0<d) (hx : 0<n-T.v*d) (kill : ∀ i, par (probesT i) ((n:ℚ)/d-T.v)=0) : a ∈ candT1 := by
  refine List.mem_filter.mpr ⟨repPrimes h co supT1 (by decide +kernel) (by decide +kernel),?_⟩
  have n2 := repSkip h hd hx 2 (by decide) (kill 0)
  have n3 := repSkip h hd hx 3 (by decide) (kill 1)
  have n5 := repSkip h hd hx 5 (by decide) (kill 2)
  have n7 := repSkip h hd hx 7 (by decide) (kill 3)
  have n13 := repSkip h hd hx 13 (by decide) (kill 4)
  have e41 := h.checkQR co 41 18 (by decide +kernel)
  have e113 := h.checkQR co 113 9 (by decide +kernel)
  have e233 := h.checkQR co 233 64 (by decide +kernel)
  simp [e41, e113, e233];omega
def supT2 : List ℤ := [41, 47, 61, 103, 113, 149, 233]
def candT2 := (prods supT2).filter fun a => qr 3 a && qr 5 a && qr 7 a && qr 13 a && qr 73 a
theorem listT2 {n d a : ℤ} (co : IsCoprime n d) (h : Rep n d T.w T.u T.v a)
     : a ∈ candT2 := by
  refine List.mem_filter.mpr ⟨repPrimes h co supT2 (by decide +kernel) (by decide +kernel),?_⟩
  have e3 := h.checkQR co 3 1 (by decide +kernel)
  have e5 := h.checkQR co 5 1 (by decide +kernel)
  have e7 := h.checkQR co 7 2 (by decide +kernel)
  have e13 := h.checkQR co 13 3 (by decide +kernel)
  have e73 := h.checkQR co 73 25 (by decide +kernel)
  simp [e3, e5, e7, e13, e73]
theorem passT : pass candT0 candT1 candT2=true := by decide +kernel
end D39.Des

/-! ## Positive39 -/

namespace D39.Des
set_option maxHeartbeats 2500000
noncomputable section
def probes (r : Roots) : I → ℕ := if r.u=E.u then probesE else probesT
theorem primeProbes (r : Roots) (h : r=E ∨ r=T) : ∀ i, (probes r i).Prime := by
  rcases h with rfl|rfl
  · exact primeE
  · exact primeT
theorem candidates {r : Roots} (hr : r=E ∨ r=T) {n d a b c : ℤ} (co : IsCoprime n d)
    (hd : 0<d) (hy : 0<n-r.v*d) (hz : 0<n-r.w*d)
    (X : Rep n d r.u r.v r.w a) (Y : Rep n d r.v r.w r.u b) (Z : Rep n d r.w r.u r.v c)
    (kill : ∀ i, par (probes r i) ((n:ℚ)/d-r.v)=0) :
    a=1 ∧ b=1 ∧ c=1 := by
  have H := testSq X.pos Y.pos Z.pos X.sf Y.sf Z.sf (tripleSq X Y Z hd hy hz)
  rcases hr with rfl|rfl
  · rcases checked (listE0 co X) (listE1 co Y hd hy kill) (listE2 co Z) passE H with ok|⟨rfl,rfl,rfl⟩
    · exact ok
    · exact (eliminateE co X Y Z).elim
  · have m := listT0 co X
    rcases checked m (listT1 co Y hd hy kill) (listT2 co Z) passT H with ok|⟨rfl,_,_⟩
    · exact ok
    · exact ((by decide +kernel : (4337261711:ℤ) ∉ candT0) m).elim

theorem coord {n d u v w : ℤ} (hd : 0<d) (X : Rep n d u v w 1) :
    ∃ a : ℚ, (n:ℚ)/d-u=a^2 := by
  obtain ⟨a,ea⟩ := X.eq
  rw [one_mul] at ea
  have e : ((n:ℚ)-u*d)*d=(a:ℚ)^2 := by exact_mod_cast ea
  exact ⟨a/d,by have dn : (d:ℚ)≠0 := by exact_mod_cast hd.ne'
                field_simp;linear_combination e⟩

theorem orderRoots {r : Roots} (hr : r=E ∨ r=T) :
    (r.w:ℚ)<r.v ∧ (r.v:ℚ)<r.u := by rcases hr with rfl|rfl <;> norm_num [E,T]

theorem positive {r : Roots} (hr : r=E ∨ r=T) {x y : ℚ} (e : y^2=cubic r x)
    (hx : (r.u:ℚ)<x) (kill : ∀ i, par (probes r i) (x-r.v)=0) :
    ∃ a b c : ℚ, x-r.u=a^2 ∧ x-r.v=b^2 ∧ x-r.w=c^2 := by
  let n := x.num
  let d := (x.den:ℤ)
  have co : IsCoprime n d := Int.isCoprime_iff_nat_coprime.mpr x.reduced
  have hd : 0<d := by unfold d;exact_mod_cast x.den_pos
  have dp : (0:ℚ)<d := by exact_mod_cast hd
  have fx : x=(n:ℚ)/d := by simp [n,d,Rat.num_div_den]
  rw [fx] at e kill hx ⊢
  have gt (k : ℤ) (h : (k:ℚ)<(n:ℚ)/d) : 0<n-k*d := by
    exact_mod_cast sub_pos.mpr ((lt_div_iff₀ dp).mp h)
  obtain ⟨h1,h2⟩ := orderRoots hr
  have hv := gt r.v (h2.trans hx)
  have hw := gt r.w (h1.trans (h2.trans hx))
  obtain ⟨z,ez⟩ := intRoot (q:=y*(d:ℚ)^2) (n:=(n-r.u*d)*(n-r.v*d)*(n-r.w*d)*d) (by
    rw [mul_pow,e];unfold cubic;push_cast;field_simp)
  obtain ⟨a,X⟩ := mkRep hd (gt r.u hx) ez
  obtain ⟨b,Y⟩ := mkRep (v:=r.w) (w:=r.u) (z:=z) hd hv (by linear_combination ez)
  obtain ⟨c,Z⟩ := mkRep (v:=r.u) (w:=r.v) (z:=z) hd hw (by linear_combination ez)
  obtain ⟨rfl,rfl,rfl⟩ := candidates hr co hd hv hw X Y Z kill
  obtain ⟨i,hi⟩ := coord hd X
  obtain ⟨j,hj⟩ := coord hd Y
  obtain ⟨k,hk⟩ := coord hd Z
  exact ⟨i,j,k,hi,hj,hk⟩
#print axioms positive
end
end D39.Des

/-! ## Half39 -/

namespace D39.Des
open WeierstrassCurve.Affine
open scoped Classical
set_option maxHeartbeats 3000000
theorem eqQ {r : Roots} {x y : ℚ} (h : (curve r ℚ).Nonsingular x y) : y^2=cubic r x :=
  (equation r x y).mp (((curve r ℚ).nonsingular_iff _ _).mp h).1

theorem halve {r : Roots} (hr : r=E ∨ r=T) {x y : ℚ} (h : (curve r ℚ).Nonsingular x y)
    {a b c : ℚ} (ea : x-r.u=a^2) (eb : x-r.v=b^2) (ec : x-r.w=c^2) (ey : y=a*b*c) :
    ∃ Q : H r, Q+Q=Point.some h := by
  let X := x+a*b+b*c+c*a
  let Y := (a+b)*(b+c)*(c+a)
  obtain ⟨o,p⟩ := orderRoots hr
  have Y0 : Y≠0 := by
    have he {s t : ℚ} (H : s^2<t^2) : s+t≠0 := by
      intro e
      rw [eq_neg_of_add_eq_zero_left e,neg_sq] at H
      exact lt_irrefl _ H
    unfold Y
    rw [add_comm c]
    exact mul_ne_zero (mul_ne_zero (he (by linarith)) (he (by linarith))) (he (by linarith))
  have eu : (r.u:ℚ)=x-a^2 := by linarith
  have ev : (r.v:ℚ)=x-b^2 := by linarith
  have ew : (r.w:ℚ)=x-c^2 := by linarith
  have ne : Y ≠ (curve r ℚ).negY X Y := by
    simp only [negY,curve,zero_mul,sub_zero]
    intro e;exact Y0 (by linear_combination e/2)
  have H : (curve r ℚ).Nonsingular X Y := by
    rw [←equation_iff_nonsingular_of_Δ_ne_zero (elliptic r ℚ hr).isUnit.ne_zero,equation,cubic,eu,ev,ew]
    unfold X Y;ring
  have S : (curve r ℚ).slope X X Y Y=a+b+c := by
    rw [slope_of_Y_ne rfl ne,div_eq_iff (sub_ne_zero.mpr ne)]
    simp only [curve,negY,eu,ev,ew,X,Y];ring
  refine ⟨Point.some H,?_⟩
  rw [Point.add_self_of_Y_ne ne,Point.some.injEq]
  simp only [S]
  simp only [addY,negY,negAddY,addX,curve,eu,ev,ew,X,Y,ey]
  constructor <;> ring

theorem onRight {r : Roots} (hr : r=E ∨ r=T) {x y : ℚ} (h : (curve r ℚ).Nonsingular x y)
    (hx : (r.u:ℚ)<x) (kill : ∀ i, par (probes r i) (x-r.v)=0) :
    ∃ Q : H r, Q+Q=Point.some h := by
  have e := eqQ h
  obtain ⟨a,b,c,ea,eb,ec⟩ := positive hr e hx kill
  rw [cubic,ea,eb,ec,←mul_pow,←mul_pow] at e
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with eq|eq
  · exact halve hr h ea eb ec eq
  · exact halve hr h (a:= -a) (by rw [neg_sq,ea]) eb ec (by rw [eq];ring)
#print axioms onRight
end D39.Des

/-! ## Killed39 -/

namespace D39.Des
open WeierstrassCurve.Affine
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000

def detector {r : Roots} (hr : r=E ∨ r=T) (i : I) : H r →+ F :=
  @charMap r hr (probes r i) ⟨primeProbes r hr i⟩

theorem right {r : Roots} (hr : r=E ∨ r=T) {P : H r} (ne : P+P≠0)
    (zero : ∀ i, detector hr i P=0) (pos : 0<χx r P) : ∃ Q : H r, Q+Q=P := by
  cases P with
  | zero => exact ⟨0,zero_add _⟩
  | @some x y h =>
    have nz : y≠0 := by
      intro H
      exact ne (Point.add_self_of_Y_eq (by simp [curve,negY,H]))
    apply onRight hr h _ zero
    have eq := eqQ h
    rw [cubic] at eq
    change 0<x-r.v at pos
    obtain ⟨l,_⟩ := orderRoots hr
    by_contra! le
    linarith only [eq,sq_pos_of_ne_zero nz,
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr le) pos.le)
        (show 0≤x-r.w by linarith)]

theorem kernel {r : Roots} (hr : r=E ∨ r=T) (P : H r)
    (zero : ∀ i, detector hr i P=0) :
    ∃ R Q : H r, R+R=0 ∧ P-R=Q+Q := by
  by_cases ne : P+P=0
  · exact ⟨P,0,ne,by simp⟩
  by_cases pos : 0<χx r P
  · obtain ⟨Q,hQ⟩ := right hr ne zero pos
    exact ⟨0,Q,by simp,by simp [hQ]⟩
  have g : (curve r ℚ).Nonsingular (r.v:ℚ) 0 := by
    rw [←equation_iff_nonsingular_of_Δ_ne_zero (elliptic r ℚ hr).isUnit.ne_zero,equation]
    simp [cubic]
  let R := Point.some g
  have e : R+R=0 := Point.add_self_of_Y_eq (by simp [curve,negY])
  have big : 0<χx r (P+R) := by
    cases P with
    | zero => exact (ne (zero_add _)).elim
    | @some x y h =>
      change ¬0<x-r.v at pos
      have lt : x<(r.v:ℚ) := by
        by_contra! L
        have ev : x=r.v := by linarith
        have eq := eqQ h
        simp [cubic,ev] at eq
        exact ne (Point.add_self_of_Y_eq (by simp [curve,negY,eq]))
      have N : ¬(x=(r.v:ℚ) ∧ y=(curve r ℚ).negY r.v 0) := fun z => lt.ne z.1
      have D := chord h g N
      dsimp only at D
      rw [sub_self,zero_mul,mul_zero,zero_mul] at D
      have dn : δ r<0 := by
        obtain ⟨l,t⟩ := orderRoots hr
        exact mul_neg_of_neg_of_pos (sub_neg.mpr t) (sub_pos.mpr l)
      have dd := sq_eq_zero_iff.mp D.1.symm
      have E := D.2
      rw [dd,mul_zero,add_zero,zero_add,add_zero] at E
      unfold R
      rw [Point.add_some N]
      change 0 < (curve r ℚ).addX x r.v ((curve r ℚ).slope x r.v y 0) - r.v
      exact pos_of_mul_neg_right (E.trans_lt dn) (sub_neg.mpr lt).le
  obtain ⟨Q,hQ⟩ := right hr (P:=P+R)
    (by rw [add_add_add_comm,e,add_zero];exact ne) (fun i => by
      rw [map_add,zero,zero_add]
      letI : Fact (probes r i).Prime := ⟨primeProbes r hr i⟩
      exact killsTwo r hr _ R (by rw [two_zsmul,e])) big
  exact ⟨R,Q,e,by rw [hQ,sub_eq_add_neg,neg_eq_of_add_eq_zero_left e]⟩
#print axioms kernel
end
end D39.Des

/-! ## Correct39 -/

namespace D39.Des
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
def mat (s : Sample) (v : I → F) (i : I) := ∑ j, v j * detector s.hr i (s.pt j)
def Good (s : Sample) := ∀ v : I → F, (∀ i, mat s v i=0) → ∀ i, v i=0
theorem col {s : Sample} {v : I → F} (h : ∀ i, mat s v i=0) (i : I) (p : ℕ)
    (ep : probes s.r i=p) (hp : Nat.Prime p) (a b c d e : F)
    (ok : ∀ j : I, ¬(p:ℤ)^2 ∣ rep gens ((s.item j).mask/2^14))
    (eq : ∀ j : I, entries s p j = ![a,b,c,d,e] j) :
    v 0*a+v 1*b+v 2*c+v 3*d+v 4*e=0 := by
  subst p
  have H := h i
  letI : Fact (probes s.r i).Prime := ⟨hp⟩
  have he (j : I) : detector s.hr i (s.pt j)= ![a,b,c,d,e] j :=
    (s.value _ j).trans ((parInt _ _ (ok j)).trans (eq j))
  unfold mat at H
  simp_rw [he] at H
  simpa [I,Fin.sum_univ_succ,add_assoc] using H
theorem goodE : Good sampleE := by
  intro v h
  have a2 := col h 0 2 rfl (by decide) 0 1 1 0 1 (by decide +kernel) (by decide +kernel)
  have a5 := col h 1 5 rfl (by decide) 1 0 0 0 0 (by decide +kernel) (by decide +kernel)
  have a13 := col h 2 13 rfl (by decide) 1 1 1 0 0 (by decide +kernel) (by decide +kernel)
  have a47 := col h 3 47 rfl (by decide) 1 1 1 1 1 (by decide +kernel) (by decide +kernel)
  have a73 := col h 4 73 rfl (by decide) 0 1 0 1 0 (by decide +kernel) (by decide +kernel)
  simp only [mul_zero,mul_one,zero_add,add_zero] at a2 a5 a13 a47 a73
  have solve : ∀ x0 x1 x2 x3 x4 : F, x1+x2+x4=0 → x0=0 → x0+x1+x2=0 → x0+x1+x2+x3+x4=0 → x1+x3=0 → x0=0 ∧ x1=0 ∧ x2=0 ∧ x3=0 ∧ x4=0 := by decide +kernel
  obtain ⟨h0,h1,h2,h3,h4⟩ := solve (v 0) (v 1) (v 2) (v 3) (v 4) a2 a5 a13 a47 a73
  intro i
  have cases : ∀ i : I, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by decide
  rcases cases i with rfl|rfl|rfl|rfl|rfl <;> assumption
theorem goodT : Good sampleT := by
  intro v h
  have a2 := col h 0 2 rfl (by decide) 1 0 1 1 0 (by decide +kernel) (by decide +kernel)
  have a3 := col h 1 3 rfl (by decide) 1 1 1 0 0 (by decide +kernel) (by decide +kernel)
  have a5 := col h 2 5 rfl (by decide) 1 0 0 1 1 (by decide +kernel) (by decide +kernel)
  have a7 := col h 3 7 rfl (by decide) 0 1 1 0 1 (by decide +kernel) (by decide +kernel)
  have a13 := col h 4 13 rfl (by decide) 0 0 0 0 1 (by decide +kernel) (by decide +kernel)
  simp only [mul_zero,mul_one,zero_add,add_zero] at a2 a3 a5 a7 a13
  have solve : ∀ x0 x1 x2 x3 x4 : F, x0+x2+x3=0 → x0+x1+x2=0 → x0+x3+x4=0 → x1+x2+x4=0 → x4=0 → x0=0 ∧ x1=0 ∧ x2=0 ∧ x3=0 ∧ x4=0 := by decide +kernel
  obtain ⟨h0,h1,h2,h3,h4⟩ := solve (v 0) (v 1) (v 2) (v 3) (v 4) a2 a3 a5 a7 a13
  intro i
  have cases : ∀ i : I, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by decide
  rcases cases i with rfl|rfl|rfl|rfl|rfl <;> assumption
def digitP (s : Sample) (v : I → F) := ∑ i, ((v i).val:ℤ) • s.pt i

theorem fixPoint (s : Sample) (ok : Good s) (P : H s.r) :
    ∃ (v : I → F) (R Q : H s.r), R+R=0 ∧ P-(digitP s v+R)=Q+Q := by
  have inj : Function.Injective (mat s) := by
    intro u v eq
    have E := ok (u-v) (fun i => by
      have e := congrFun eq i
      simp only [mat,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib] at e ⊢
      exact sub_eq_zero.mpr e)
    exact sub_eq_zero.mp (funext E)
  obtain ⟨v,hv⟩ := (Fintype.bijective_iff_injective_and_card (mat s)).mpr ⟨inj,rfl⟩ |>.2
    (fun i => detector s.hr i P)
  have kill (i : I) : detector s.hr i (P-digitP s v)=0 := by
    rw [map_sub,sub_eq_zero,digitP,map_sum]
    have h := (congrFun hv i).symm
    simpa only [mat,map_zsmul,zsmul_eq_mul,Int.cast_natCast,ZMod.natCast_zmod_val] using h
  obtain ⟨R,Q,hR,hQ⟩ := kernel _ _ kill
  exact ⟨v,R,Q,hR,by rw [←sub_sub,hQ]⟩
#print axioms fixPoint
end
end D39.Des

/-! ## HeightA -/

namespace D39.Des
open WeierstrassCurve.Affine
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
def A (r : Roots) := r.v-r.u
def B (r : Roots) := r.v-r.w
def size (x : ℚ) := max |x.num| (x.den:ℤ)
def ht {r : Roots} : H r → ℤ
  | .zero => 1
  | @WeierstrassCurve.Affine.Point.some _ _ _ x _ _ => size (x-r.v)

theorem szpos (x : ℚ) : 0<size x :=
  lt_of_lt_of_le (by exact_mod_cast x.den_pos) (le_max_right _ _)
theorem hp {r : Roots} (P : H r) : 0<ht P := by
  cases P with
  | zero => exact Int.one_pos
  | some _ => exact szpos _

theorem clearFactor {n d c p k : ℤ} (co : IsCoprime n d)
    (h : (n^2-c*d^2)^2 ∣ k*(n+p*d)) : (n^2-c*d^2)^2 ∣ k*(p^2-c)^2 := by
  have H : IsCoprime (n^2-c*d^2) d := by
    convert cpShift (co.mul_left co) (c*d) using 1
    ring
  have C : IsCoprime ((n^2-c*d^2)^2) (d^4) := H.pow_left.pow_right
  apply C.dvd_of_dvd_mul_right
  obtain ⟨u,hu⟩ := h
  refine ⟨k-u*(n-p*d)*((n^2-c*d^2)+(p^2-c)*d^2),?_⟩
  linear_combination -(n-p*d)*((n^2-c*d^2)+(p^2-c)*d^2)*hu

def factor (a b : ℤ) := 4*(b^2-a*b)^2*(a^2-a*b)^2*(0^2-a*b)^2
theorem cancelDen {n d a b k : ℤ} (co : IsCoprime n d)
    (h : (n^2-a*b*d^2)^2 ∣ k*(4*n*(n+a*d)*(n+b*d)*d)) :
    (n^2-a*b*d^2)^2 ∣ k*factor a b := by
  have H : IsCoprime (n^2-a*b*d^2) d := by
    convert cpShift (co.mul_left co) (a*b*d) using 1
    ring
  rw [←mul_assoc] at h
  have j := H.pow_left.dvd_of_dvd_mul_right h
  have k1 := clearFactor (p:=b) (k:=k*4*n*(n+a*d)) (c:=a*b) co (by convert j using 1;ring)
  have k2 := clearFactor (p:=a) (k:=k*4*(b^2-a*b)^2*n) (c:=a*b) co (by convert k1 using 1;ring)
  have k3 := clearFactor (p:=0) (k:=k*4*(b^2-a*b)^2*(a^2-a*b)^2) (c:=a*b) co (by convert k2 using 1;ring)
  unfold factor
  convert k3 using 1;ring

theorem bound4 {x y : ℚ} {a b : ℤ} (ha : a<0) (hb : 0<b)
    (e : (x^2-(a:ℚ)*b)^2=y*(4*x*(x+a)*(x+b))) :
    size x^4 ≤ factor a b * size y := by
  have ab : a*b≤ -1 := by have := mul_neg_of_neg_of_pos ha hb;omega
  have fp : 0<factor a b := by
    have g : 0<b^2-a*b := by nlinarith
    have f : 0<a^2-a*b := by nlinarith
    have q : 0<(0:ℤ)^2-a*b := by nlinarith
    unfold factor;positivity
  let n := x.num
  let d := (x.den:ℤ)
  have co : IsCoprime n d := Int.isCoprime_iff_nat_coprime.mpr x.reduced
  have dp : 0<d := by unfold d;exact_mod_cast x.den_pos
  have e1 : (n^2-a*b*d^2)^2*y.den = y.num*(4*n*(n+a*d)*(n+b*d)*d) := by
    have k : x=(n:ℚ)/d := by simp [d,n,Rat.num_div_den]
    have d0 : (d:ℚ)≠0 := by exact_mod_cast dp.ne'
    have y0 : (y.den:ℚ)≠0 := by exact_mod_cast y.den_ne_zero
    rw [k,←Rat.num_div_den y] at e
    field_simp at e
    apply Int.cast_injective (α:=ℚ)
    push_cast;linear_combination e
  have dvd := cancelDen co (a:=a) (b:=b) (k:=y.num) ⟨_,e1.symm⟩
  have L : size x^2 ≤ n^2-a*b*d^2 := by
    have H := mul_le_mul_of_nonneg_right ab (sq_nonneg d)
    change max |n| d ^ 2 ≤ _
    rcases max_choice |n| d with h|h <;> rw [h]
    · rw [sq_abs];linarith [sq_nonneg d]
    · linarith [sq_nonneg n]
  have pos : 0<n^2-a*b*d^2 := lt_of_lt_of_le (pow_pos (szpos x) _) L
  have nz : y.num ≠ 0 := by
    intro he;rw [he,zero_mul] at e1
    exact (mul_pos (pow_pos pos 2) (show (0:ℤ)<y.den by exact_mod_cast y.den_pos)).ne' e1
  calc
    _ = (size x^2)^2 := by ring
    _ ≤ (n^2-a*b*d^2)^2 := by gcongr
    _ ≤ |y.num*factor a b| := by
      apply Int.le_of_dvd (abs_pos.mpr (mul_ne_zero nz fp.ne'))
      rcases le_total 0 (y.num*factor a b) with hl|hl
      · rwa [abs_of_nonneg hl]
      · rw [abs_of_nonpos hl];exact dvd_neg.mpr dvd
    _ ≤ _ := by rw [abs_mul,abs_of_pos fp,mul_comm];exact mul_le_mul_of_nonneg_left (le_max_left ..) fp.le
end
end D39.Des

/-! ## HeightB -/

namespace D39.Des
open WeierstrassCurve.Affine
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000

theorem shifted {r : Roots} {x y : ℚ} (h : (curve r ℚ).Nonsingular x y) :
    y^2=(x-r.v)*(x-r.v+A r)*(x-r.v+B r) := by
  rw [eqQ h,cubic];unfold A B;push_cast;ring

theorem tangentId {x y m a b : ℚ} (h : y^2=x*(x+a)*(x+b))
    (e : 2*y*m=3*x^2+2*(a+b)*x+a*b) :
    (x^2-a*b)^2=(m^2-a-b-2*x)*(4*x*(x+a)*(x+b)) := by
  linear_combination 4*m^2*h - (2*y*m+3*x^2+2*(a+b)*x+a*b)*e

theorem doubleLower {r : Roots} (hr : r=E ∨ r=T) (P : H r) (ne : P+P≠0) :
    ht P^4 ≤ factor (A r) (B r)*ht (P+P) := by
  cases P with
  | zero => exact (ne (zero_add _)).elim
  | @some x y h =>
    have H : y ≠ (curve r ℚ).negY x y := fun z => ne (Point.add_self_of_Y_eq z)
    rw [Point.add_self_of_Y_ne H]
    simp only [ht]
    apply bound4
    · rcases hr with rfl|rfl <;> norm_num [A,E,T]
    · rcases hr with rfl|rfl <;> norm_num [B,E,T]
    let m := (curve r ℚ).slope x x y y
    have e : 2*y*m=3*(x-r.v)^2+2*((A r:ℚ)+B r)*(x-r.v)+A r*(B r:ℚ) := by
      have S := (eq_div_iff (sub_ne_zero.mpr H)).mp (slope_of_Y_ne rfl H)
      change m*_=_ at S
      simp only [negY,curve,A,B,Int.cast_sub] at S ⊢
      linear_combination S
    have j := tangentId (shifted h) e
    have add : (curve r ℚ).addX x x m-r.v=m^2-A r-B r-2*(x-r.v) := by
      simp only [addX,curve,A,B,Int.cast_sub];ring
    rw [←add] at j
    exact j

theorem sizeBound {x : ℚ} {n d : ℤ} (hd : 0<d) (e : x*d=n) :
    size x ≤ max |n| d := by
  have co : IsCoprime x.num (x.den:ℤ) := Int.isCoprime_iff_nat_coprime.mpr x.reduced
  have E : x.num*d=n*x.den := by
    have h : (x.den:ℚ)≠0 := by exact_mod_cast x.den_ne_zero
    rw [←x.num_div_den] at e
    field_simp at e
    rw [mul_comm n];exact_mod_cast e
  obtain ⟨k,hk⟩ := co.symm.dvd_of_dvd_mul_left (show (x.den:ℤ) ∣ x.num*d by rw [E];exact dvd_mul_left ..)
  have h0 : 0<(x.den:ℤ) := by exact_mod_cast x.den_pos
  have kp : 0<k := pos_of_mul_pos_right (hk ▸ hd : 0<(x.den:ℤ)*k) h0.le
  have en : x.num*k=n := mul_left_cancel₀ h0.ne' (by rw [hk] at E;linear_combination E)
  unfold size
  apply max_le_max
  · rw [←en,abs_mul,abs_of_pos kp]
    exact le_mul_of_one_le_right (abs_nonneg _) (by omega)
  · rw [hk]
    exact le_mul_of_one_le_right h0.le (by omega)

theorem numY {x y : ℚ} {a b : ℤ} (h : y^2=x*(x+a)*(x+b)) :
    ∃ l : ℤ, y*(x.den:ℚ)^2=l ∧ |l|≤(1+|a|)*(1+|b|)*size x^2 := by
  let n := x.num
  let d := (x.den:ℤ)
  have dp : 0<d := by unfold d;exact_mod_cast x.den_pos
  have E : (y*(x.den:ℚ)^2)^2= ((n*(n+a*d)*(n+b*d)*d:ℤ):ℚ) := by
    rw [mul_pow,h]
    generalize e : x.den=D
    have he : x=(n:ℚ)/d := by simp [n,d,Rat.num_div_den]
    have hd : (d:ℚ)≠0 := by exact_mod_cast dp.ne'
    have ee : (D:ℚ)=(d:ℚ) := by simp [d,←e]
    rw [ee,he];push_cast;field_simp
  obtain ⟨l,el⟩ := intRoot E
  have e : (y*(x.den:ℚ)^2)^2=(l:ℚ)^2 := by rw [E,el,Int.cast_pow]
  suffices H : |l|≤(1+|a|)*(1+|b|)*size x^2 by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with h1|h1
    · exact ⟨l,h1,H⟩
    · exact ⟨-l,by rw [Int.cast_neg,h1],by rwa [abs_neg]⟩
  have hn : |n|≤size x := le_max_left .. 
  have hd : |d|≤size x := by rw [abs_of_pos dp];exact le_max_right ..
  have bound (c : ℤ) : |n+c*d| ≤ (1+|c|)*size x := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,add_mul,one_mul]
    exact add_le_add hn (mul_le_mul_of_nonneg_left hd (abs_nonneg _))
  have sx := szpos x
  have H : |l|^2≤((1+|a|)*(1+|b|))* (size x^2)^2 := by
    rw [←abs_pow,←el,abs_mul,abs_mul,abs_mul]
    calc
      _ ≤ size x*((1+|a|)*size x)*((1+|b|)*size x)*size x := by
        gcongr <;> apply bound
      _ = _ := by ring
  have J : 1≤(1+|a|)*(1+|b|) := one_le_mul_of_one_le_of_one_le (by simp) (by simp)
  by_contra! big
  linarith only [H,mul_pos (sub_pos.mpr big) (show 0< |l|+(1+|a|)*(1+|b|)*size x^2 by positivity),
    mul_nonneg (sub_nonneg.mpr J) (show 0≤(1+|a|)*(1+|b|)*size x^4 by positivity)]
end
end D39.Des

/-! ## HeightC -/

namespace D39.Des
open WeierstrassCurve.Affine
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000

def cost (a b M N V : ℤ) := |M*N| + |N^2+2*(a+b)*N*M+a*b*M^2| +
    |a*b*N*M| + |2*V*M| *((1+|a|)*(1+|b|)) + (|M|+|N|)^2
def poly (a b M N V n d l : ℤ) := M*N*n^2 + (N^2+2*(a+b)*N*M+a*b*M^2)*n*d +
    a*b*N*M*d^2 - 2*V*M*l

theorem normPoly {a b M N V n d l s : ℤ} (sp : 0<s) (hn : |n|≤s) (hd : |d|≤s)
    (hl : |l|≤(1+|a|)*(1+|b|)*s^2) :
    max |poly a b M N V n d l| ((M*n-N*d)^2) ≤ cost a b M N V*s^2 := by
  let J := N^2+2*(a+b)*N*M+a*b*M^2
  have h1 : |M*N*n^2|≤ |M*N| *s^2 := by rw [abs_mul,abs_pow];gcongr
  have h2 : |J*n*d|≤ |J| *s^2 := by rw [mul_assoc,abs_mul,abs_mul n,sq];gcongr
  have h3 : |a*b*N*M*d^2|≤ |a*b*N*M| *s^2 := by rw [abs_mul,abs_pow];gcongr
  have h4 : |2*V*M*l|≤ |2*V*M| *((1+|a|)*(1+|b|))*s^2 := by
    rw [abs_mul,mul_assoc |2*V*M|];gcongr
  apply max_le
  · unfold poly cost
    apply (abs_sub _ _).trans
    rw [add_mul _ ((|M|+|N|)^2)]
    apply le_trans _ (le_add_of_nonneg_right (by positivity))
    rw [add_mul _ (|2*V*M| *_),add_mul _ |a*b*N*M|,add_mul |M*N|]
    exact add_le_add ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add h1 h2)) h3)) h4
  · have he : |M*n-N*d| ≤ (|M|+|N|)*s := by
      apply (abs_sub _ _).trans
      rw [add_mul,abs_mul,abs_mul];gcongr
    rw [←sq_abs]
    apply le_trans (pow_le_pow_left₀ (abs_nonneg _) he 2)
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (sq_nonneg _)

theorem chordId {x u y v m a b : ℚ} (hx : y^2=x*(x+a)*(x+b)) (hu : v^2=u*(u+a)*(u+b))
    (hm : m*(x-u)=y-v) :
    (m^2-a-b-x-u)*(x-u)^2 = u*x^2+(u^2+2*(a+b)*u+a*b)*x+a*b*u-2*y*v := by
  linear_combination (m*(x-u)+y-v)*hm + hx + hu

theorem chordBound {x u y v m a b : ℚ} {A B M N V : ℤ}
    (ea : a=A) (eb : b=B) (mp : 0<M) (eu : u=(N:ℚ)/M) (ev : v=(V:ℚ)/M)
    (hx : y^2=x*(x+a)*(x+b)) (hu : v^2=u*(u+a)*(u+b))
    (hm : m*(x-u)=y-v) (ne : x≠u) :
    size (m^2-a-b-x-u) ≤ cost A B M N V * size x^2 := by
  subst a b
  obtain ⟨l,el,hl⟩ := numY hx
  let n := x.num
  let d := (x.den:ℤ)
  have dp : 0<d := by unfold d;exact_mod_cast x.den_pos
  have dx : (d:ℚ)≠0 := by exact_mod_cast dp.ne'
  have mx : (M:ℚ)≠0 := by exact_mod_cast mp.ne'
  have xn : x=(n:ℚ)/d := by simp [n,d,Rat.num_div_den]
  have nz : M*n-N*d≠0 := by
    intro eq;apply ne
    rw [xn,eu,div_eq_div_iff dx mx]
    rw [mul_comm];exact_mod_cast sub_eq_zero.mp eq
  refine le_trans (sizeBound (n:=poly A B M N V n d l) (sq_pos_of_ne_zero nz) ?_)
    (normPoly (szpos x) (le_max_left ..) (by rw [abs_of_pos dp];exact le_max_right ..) hl)
  have D := chordId hx hu hm
  have L : (l:ℚ)=y*(d:ℚ)^2 := by simpa only [d,Int.cast_natCast] using el.symm
  have U : (u:ℚ)*M=N := (eq_div_iff mx).mp eu
  have T : (v:ℚ)*M=V := (eq_div_iff mx).mp ev
  have X : x*d=n := (eq_div_iff dx).mp xn
  unfold poly
  push_cast only [Int.cast_sub,Int.cast_mul,Int.cast_add,Int.cast_pow,Int.cast_ofNat]
  rw [←U,←T,←X,L]
  linear_combination (M:ℚ)^2*(d:ℚ)^2*D

theorem addBound {r : Roots} (Q : H r) : ∃ C : ℤ, ∀ P : H r, P≠Q → P≠ -Q →
    ht (P+Q) ≤ C*ht P^2 := by
  cases Q with
  | zero =>
    refine ⟨1,fun P _ _ => ?_⟩
    rw [←Point.zero_def,add_zero]
    nlinarith [show 1≤ht P by have := hp P;omega]
  | @some u v g =>
    let U := u-r.v
    let M : ℤ := U.den*v.den
    let N : ℤ := U.num*v.den
    let V : ℤ := v.num*U.den
    have mp : 0<M := by unfold M;have := U.den_pos;have := v.den_pos;positivity
    have eu : U=(N:ℚ)/M := by
      have h : (v.den:ℚ)≠0 := by exact_mod_cast v.den_ne_zero
      unfold N M;push_cast;rw [mul_div_mul_right _ _ h,Rat.num_div_den]
    have ev : v=(V:ℚ)/M := by
      have h : (U.den:ℚ)≠0 := by exact_mod_cast U.den_ne_zero
      unfold V M;push_cast;rw [mul_comm (U.den:ℚ),mul_div_mul_right _ _ h,Rat.num_div_den]
    refine ⟨max (size U) (cost (A r) (B r) M N V),?_⟩
    rintro (_|@⟨x,y,h⟩) ne ne'
    · rw [←Point.zero_def,zero_add]
      change size U ≤ _ * (1:ℤ)^2
      rw [one_pow,mul_one];exact le_max_left .. 
    have nx : x≠u := by
      rintro rfl
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((eqQ h).trans (eqQ g).symm) with H|H
      · exact ne (Point.some.injEq .. |>.mpr ⟨rfl,H⟩)
      · apply ne'
        rw [Point.neg_some,Point.some.injEq]
        exact ⟨rfl,by simp [curve,negY,H]⟩
    let m := (curve r ℚ).slope x u y v
    have hm : m*((x-r.v)-U)=y-v := by
      unfold U; rw [sub_sub_sub_cancel_right]
      exact (eq_div_iff (sub_ne_zero.mpr nx)).mp (slope_of_X_ne nx)
    have k := chordBound rfl rfl mp eu ev (shifted h) (shifted g) hm
      (by unfold U;intro e;exact nx (by linarith))
    rw [Point.add_some (fun e => nx e.1)]
    simp only [ht]
    have j : (curve r ℚ).addX x u m-r.v=m^2-A r-B r-(x-r.v)-U := by
      simp only [addX,curve,A,B,Int.cast_sub,U];ring
    rw [←j] at k
    exact k.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (sq_nonneg _))
end
end D39.Des

/-! ## HeightD -/

namespace D39.Des
open WeierstrassCurve.Affine
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
def tag {r : Roots} : H r → ℤ × ℤ × Fin 3
  | .zero => (0,0,0)
  | @WeierstrassCurve.Affine.Point.some _ _ _ x y _ =>
    ((x-r.v:ℚ).num,(x-r.v:ℚ).den,if 0≤y then 1 else 2)

theorem tagInj (r : Roots) : Function.Injective (tag (r:=r)) := by
  rintro (_|@⟨x,y,h⟩) (_|@⟨u,v,g⟩) e
  · rfl
  · simp only [tag,Prod.mk.injEq] at e;split_ifs at e <;> simp_all
  · simp only [tag,Prod.mk.injEq] at e;split_ifs at e <;> simp_all
  simp only [tag,Prod.mk.injEq] at e
  have hn := e.1
  have hd : (x-r.v:ℚ).den=(u-r.v:ℚ).den := by exact_mod_cast e.2.1
  have ex : x-r.v=u-r.v := by
    have H := (x-r.v:ℚ).num_div_den.symm
    rw [hn,hd,Rat.num_div_den] at H
    exact H
  have xe : x=u := by linarith
  subst u
  rw [Point.some.injEq]
  refine ⟨rfl,?_⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((eqQ h).trans (eqQ g).symm) with H|H
  · exact H
  have z := e.2.2
  split_ifs at z <;> first | contradiction | linarith

theorem boundedFinite (r : Roots) (m : ℤ) (hm : 0<m) :
    Finite {P : H r // ht P ≤ m} := by
  apply Set.finite_coe_iff.mpr
  apply Set.Finite.of_injOn (f:=tag)
    (t:=Set.Icc (-m) m ×ˢ (Set.Icc 0 m ×ˢ Set.univ))
  · rintro (_|@⟨x,y,h⟩) e
    · exact ⟨⟨by simp [tag,hm.le],hm.le⟩,⟨le_rfl,hm.le⟩,Set.mem_univ _⟩
    change max |(x-r.v:ℚ).num| ((x-r.v:ℚ).den:ℤ) ≤ m at e
    exact ⟨abs_le.mp (max_le_iff.mp e).1,⟨Int.natCast_nonneg _,(max_le_iff.mp e).2⟩,Set.mem_univ _⟩
  · exact (tagInj r).injOn
  · exact (Set.finite_Icc ..).prod ((Set.finite_Icc ..).prod (Set.finite_univ))

def phi {r : Roots} (f : Transfer r) : H r →+ G ⧸ lat :=
  AddMonoidHom.mk' (fun P => lat.mkQ ((4:ℤ) • f.hom P))
    (by intro X Y;dsimp only;rw [map_add,smul_add,map_add])

theorem killsLat {r : Roots} (f : Transfer r) {P : H r} (h : f.hom P ∈ lat) :
    phi f P=0 := by
  change lat.mkQ ((4:ℤ) • f.hom P)=0
  rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  exact lat.smul_mem _ h

theorem killsFour {r : Roots} (f : Transfer r) {P : H r} (h : P+P+(P+P)=0) : phi f P=0 := by
  change lat.mkQ ((4:ℤ) • f.hom P)=0
  rw [←map_zsmul,show (4:ℤ)=2+2 by decide,add_smul,two_zsmul,h,map_zero,map_zero]

abbrev Two (r : Roots) := {Q : H r // Q+Q=0}
theorem twoFinite {r : Roots} (f : Transfer r) : Finite (Two r) := by
  apply Finite.of_injective (fun Q : Two r => label (f.hom Q.val))
  intro X Y eq
  exact Subtype.ext (f.inj (labelInj (by rw [←map_add,X.property,map_zero])
    (by rw [←map_add,Y.property,map_zero]) eq))

abbrev Digits (s : Sample) := (I → F) × Two s.r
def offset (s : Sample) (D : Digits s) : H s.r := -(digitP s D.1+D.2.val)

theorem offsetGood (s : Sample) (f : Transfer s.r) (top : Top s)
    (mem : ∀ i, f.hom (basis4 s i) ∈ lat) (D : Digits s) : phi f (offset s D)=0 := by
  have good (i : I) : phi f (s.pt i)=0 := by
    by_cases H : i=4
    · subst i
      obtain ⟨ns,e⟩ := top
      apply killsFour
      rw [e]
      exact Point.add_self_of_Y_eq (by simp [curve,negY])
    · have ine : i.val≠4 := fun h => H (Fin.ext h)
      have he : (⟨i.val,by have := i.isLt;change i.val<5 at this;omega⟩:Fin 4).castSucc=i := rfl
      rw [←he]
      exact killsLat f (mem _)
  have z := killsFour f (P:=D.2.val) (by rw [D.2.property,zero_add])
  simp [offset,digitP,map_sum,map_zsmul,good,z]
end
end D39.Des

/-! ## HeightE -/

namespace D39.Des
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000

theorem descend (s : Sample) (f : Transfer s.r) (good : Good s) (top : Top s)
    (mem : ∀ i, f.hom (basis4 s i) ∈ lat) :
    ∃ M : ℤ, ∀ m, M≤m → 0<m → ∀ P : H s.r, ht P≤m →
      ∃ Q : H s.r, ht Q≤m ∧ phi f P=(2:ℤ) • phi f Q := by
  haveI : Finite (Two s.r) := twoFinite f
  choose C bound using (fun D : Digits s => addBound (offset s D))
  let L := factor (A s.r) (B s.r)
  have lp : 0<L := by
    have h : ∀ r, r=E ∨ r=T → 0<factor (A r) (B r) := by
      intro r h;rcases h with rfl|rfl <;> norm_num [factor,A,B,E,T]
    exact h _ s.hr
  obtain ⟨M,H⟩ := (Set.finite_range (fun D => L*C D)).bddAbove
  refine ⟨M,?_⟩
  intro m hm pm P ph
  by_cases zero : phi f P=0
  · exact ⟨0,show (1:ℤ)≤m by omega,by simp [zero]⟩
  obtain ⟨v,R,Q,hR,hQ⟩ := fixPoint s good P
  let D : Digits s := (v,⟨R,hR⟩)
  have z := offsetGood s f top mem D
  have e : P+offset s D=Q+Q := hQ
  have t : phi f P=(2:ℤ) • phi f Q := by
    rw [two_zsmul,←map_add,←e,map_add,z,add_zero]
  have n : Q+Q≠0 := by intro he;apply zero;rw [t,two_zsmul,←map_add,he,map_zero]
  have ne : P≠offset s D := fun eq => zero ((congrArg (phi f) eq).trans z)
  have ne' : P≠ -offset s D := by intro eq;apply zero;rw [eq,map_neg,z,neg_zero]
  have hC := bound D P ne ne'
  rw [e] at hC
  have T : L*C D≤m := le_trans (H (Set.mem_range_self D)) hm
  have hc : 0<L*C D := mul_pos lp (pos_of_mul_pos_left ((hp _).trans_le hC) (sq_nonneg _))
  have k : ht Q^4 ≤ m^4 := by
    calc
      _ ≤ L*ht (Q+Q) := doubleLower s.hr Q n
      _ ≤ L*(C D*ht P^2) := mul_le_mul_of_nonneg_left hC lp.le
      _ = (L*C D)*ht P^2 := by ring
      _ ≤ m*m^2 := by have := hp P;gcongr
      _ ≤ m^4 := by linarith only [mul_nonneg (show 0≤m-1 by omega) (show 0≤m^3 by positivity)]
  exact ⟨Q,le_of_pow_le_pow_left₀ (by decide : (4:ℕ)≠0) pm.le k,t⟩

theorem multiples (s : Sample) (f : Transfer s.r) (good : Good s) (top : Top s)
    (mem : ∀ i, f.hom (basis4 s i) ∈ lat) (P : H s.r) :
    ∃ m : ℤ, m≠0 ∧ m • f.hom P ∈ lat := by
  obtain ⟨M,hM⟩ := descend s f good top mem
  let m := max M (ht P)
  have mp : 0<m := lt_of_lt_of_le (hp P) (le_max_right ..)
  haveI := boundedFinite s.r m mp
  have step (k : ℕ) : ∃ Q : {Q : H s.r // ht Q≤m}, phi f P=(2:ℤ)^k • phi f Q.val := by
    induction k with
    | zero => exact ⟨⟨P,le_max_right ..⟩,by simp⟩
    | succ k ih =>
      obtain ⟨X,hX⟩ := ih
      obtain ⟨Y,hY,e⟩ := hM m (le_max_left ..) mp X.val X.property
      exact ⟨⟨Y,hY⟩,by rw [hX,e,pow_succ,mul_smul]⟩
  choose Q hQ using step
  obtain ⟨i,j,ne,eq⟩ := Finite.exists_ne_map_eq_of_infinite Q
  have nn : (2:ℤ)^i-2^j≠0 := sub_ne_zero.mpr ((pow_right_strictMono₀ (by decide : (1:ℤ)<2)).injective.ne ne)
  have he : ((2:ℤ)^i-2^j) • phi f P=0 := by
    rw [sub_smul]
    have hi := hQ i
    rw [eq] at hi
    exact sub_eq_zero.mpr (calc
      _ = (2:ℤ)^i • (2:ℤ)^j • phi f (Q j).val := congrArg ((2:ℤ)^i • ·) (hQ j)
      _ = (2:ℤ)^j • (2:ℤ)^i • phi f (Q j).val := smul_comm .. 
      _ = _ := by rw [←hi])
  refine ⟨(2^i-2^j)*4,mul_ne_zero nn (by decide),?_⟩
  rw [mul_smul,←Submodule.Quotient.mk_eq_zero,←Submodule.mkQ_apply,map_zsmul]
  exact he

theorem allLat (P : G) : ∃ m : ℤ, m≠0 ∧ m • P ∈ lat := by
  obtain ⟨X,Y,eq⟩ := splitDouble P
  obtain ⟨i,hi,g⟩ := multiples sampleE base goodE topE
    (fun j => Submodule.subset_span (Set.mem_range_self (f:=points8) (.inl j))) X
  obtain ⟨j,hj,h⟩ := multiples sampleT twist goodT topT
    (fun k => Submodule.subset_span (Set.mem_range_self (f:=points8) (.inr k))) Y
  refine ⟨i*j*2,by exact mul_ne_zero (mul_ne_zero hi hj) (by decide),?_⟩
  rw [mul_smul,two_zsmul,eq,smul_add]
  apply lat.add_mem
  · rw [mul_comm,mul_smul];exact lat.smul_mem _ g
  · rw [mul_smul];exact lat.smul_mem _ h
#print axioms allLat
end
end D39.Des

/-! ## Exact39 -/

namespace D39
theorem rankEight : Module.rank ℤ G = 8 := by
  refine le_antisymm ?_ rankLower
  suffices h : Module.rank ℤ G ≤ (↑(8:ℕ) : Cardinal) by simpa using h
  apply _root_.rank_le
  intro s li
  choose m nz hm using fun i : s => Des.allLat (i:G)
  let z : s → lat := fun i => ⟨m i • (i:G),hm i⟩
  have l : LinearIndependent ℤ z := by
    apply LinearIndependent.of_comp lat.subtype
    rw [Fintype.linearIndependent_iff]
    intro u hu i
    change ∑ j, u j • (m j • (j:G))=0 at hu
    simp only [←mul_smul] at hu
    exact (mul_eq_zero.mp (Fintype.linearIndependent_iff.mp li (fun j => u j*m j) hu i)).resolve_right (nz i)
  have card : Cardinal.mk s ≤ Cardinal.mk (Fin 4 ⊕ Fin 4) :=
    (l.cardinal_le_rank.trans (rank_span_le _)).trans Cardinal.mk_range_le
  simpa [Cardinal.mk_fintype] using card
theorem exact39 : triple a b c ∧ (curve E K).IsElliptic ∧
    (αx:K) ≠ 0 ∧ (αy:K) ≠ 0 ∧
    (∀ x y : K, (curve E K).Equation (αx*x+shift) (αy*y) ↔
        y^2=(a*x+1)*(b*x+1)*(c*x+1)) ∧
    Nonempty (tors ≃+ (ZMod 4 × ZMod 4)) ∧ Module.rank ℤ (MW E K) = 8 :=
  ⟨dujella39.1,dujella39.2.1,dujella39.2.2.1,dujella39.2.2.2.1,
   dujella39.2.2.2.2.1,dujella39.2.2.2.2.2.1,rankEight⟩
#print axioms rankEight
#print axioms exact39
#check exact39
end D39

#print axioms D39.witness
#print axioms D39.torsionData
#print axioms D39.validE
#print axioms D39.validT
#print axioms D39.rankglobalE
#print axioms D39.rankglobalT
