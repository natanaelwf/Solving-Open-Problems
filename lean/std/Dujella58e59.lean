import Std

/- Dujella 5.8 and 5.9. Construction by Natanael Wildner Fraga. Lean 4.24.0. -/

/- Certificate -/

/- Common-denominator certificate for Natanael Wildner Fraga's family. Integer coefficients are in order of increasing exponent. The kernel checks list equality. -/
namespace Dujella.Family

def ev (x : Rat) : List Int → Rat
  | [] => 0
  | a :: p => a + x * ev x p

def plus : List Int → List Int → List Int
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a+b) :: plus p q

def times (p : List Int) : List Int → List Int
  | [] => []
  | [a] => p.map (a * ·)
  | a :: b :: q => plus (p.map (a * ·)) (0 :: times p (b :: q))

theorem ev_plus (x : Rat) (p q : List Int) :
    ev x (plus p q) = ev x p + ev x q := by
  induction p generalizing q with
  | nil => simp [ev, plus, Rat.zero_add]
  | cons a p ih =>
    cases q with
    | nil => simp [ev, plus, Rat.add_zero]
    | cons b q => simp only [ev, plus, Rat.intCast_add, ih]; grind

theorem ev_scale (x : Rat) (p : List Int) (a : Int) :
    ev x (p.map (a * ·)) = a * ev x p := by
  induction p with
  | nil => simp [ev]
  | cons b p ih => simp only [List.map_cons, ev, Rat.intCast_mul, ih]; grind

theorem ev_times (x : Rat) (p q : List Int) :
    ev x (times p q) = ev x p * ev x q := by
  induction q with
  | nil => simp [times, ev]
  | cons a q ih =>
    cases q with
    | nil => simp [times, ev, ev_scale, Rat.add_zero, Rat.mul_comm]
    | cons b q =>
      rw [times, ev_plus, ev_scale, ev, ih]
      simp only [ev, Rat.intCast_zero]
      grind

def identity (d p q r : List Int) : Prop :=
  plus (times p q) (0 :: times d d) = times r r

theorem specialize {d p q r : List Int} (h : identity d p q r) (x : Rat) :
    ev x p * ev x q + x * ev x d * ev x d = ev x r * ev x r := by
  unfold identity at h
  have H := congrArg (ev x) h
  rw [ev_plus, ev_times, ev, ev_times, ev_times] at H
  simp only [Rat.intCast_zero] at H
  grind

def den : List Int := [153055008, -11269383552, 356244873984, -6427589687424, 69289249796352, -297585572833152, -2450419800399616, 29739892577484160, -21923586192954496, -179837959434407808, -771363731211269376, -7693717389598506624, -23298108375768504576, -58952873767677886848, -148867000887531851520, -228350911930787604608, -244374255648991143232, -228350911930787604608, -148867000887531851520, -58952873767677886848, -23298108375768504576, -7693717389598506624, -771363731211269376, -179837959434407808, -21923586192954496, 29739892577484160, -2450419800399616, -297585572833152, 69289249796352, -6427589687424, 356244873984, -11269383552, 153055008]

def pa : List Int := [-4782969, 1179621873, -64972585728, 1521760252896, -17412641736840, 116111812840488, -916723475782624, 6721677308317888, -2630855996801548, -68007976296852084, -283804448645808192, -2415576406934990688, -8474479814574332952, -24040407783584342856, -65872132259211777696, -129744457395840844544, -200528550510074509606, -284214124858356892202, -283051373127615118464, -114192486748310112480, -45271308711591459960, -20418830794758728616, -1636491874071664416, -332289166845208128, -143653095583614892, 100034859487696876, -6129558276357184, -891288106413984, 55067626789272, 12742285764168, -1936594518624, 116949142656, -3499538985, 43046721]

def pb : List Int := [-43046721, 3499538985, -116949142656, 1936594518624, -12742285764168, -55067626789272, 891288106413984, 6129558276357184, -100034859487696876, 143653095583614892, 332289166845208128, 1636491874071664416, 20418830794758728616, 45271308711591459960, 114192486748310112480, 283051373127615118464, 284214124858356892202, 200528550510074509606, 129744457395840844544, 65872132259211777696, 24040407783584342856, 8474479814574332952, 2415576406934990688, 283804448645808192, 68007976296852084, 2630855996801548, -6721677308317888, 916723475782624, -116111812840488, 17412641736840, -1521760252896, 64972585728, -1179621873, 4782969]

def pc : List Int := [-76527504, 7751952720, -298597513536, 5186011988160, -27670753123776, -319851890599104, 4194259771647680, -1128490196970304, -123419054251409408, 146264286817114240, 263897913974983104, 1994863744171303872, 24953971915203706944, 57099043280389410624, 121270137161741536704, 298038698915760425920, 210908672851801325920, -210908672851801325920, -298038698915760425920, -121270137161741536704, -57099043280389410624, -24953971915203706944, -1994863744171303872, -263897913974983104, -146264286817114240, 123419054251409408, 1128490196970304, -4194259771647680, 319851890599104, 27670753123776, -5186011988160, 298597513536, -7751952720, 76527504]

def pd : List Int := [-19131876, 1606368996, -65245943232, 1730697554880, -32639101878240, 441940262701536, -4245130510384960, 26830961366320448, -81912376717587440, 5025951756411376, -166928477576183232, -3553032809897956416, -1065269954834915616, -14637241424375176416, -24629428183544867136, 8575132547788121920, -43537524155236560728, 43537524155236560728, -8575132547788121920, 24629428183544867136, 14637241424375176416, 1065269954834915616, 3553032809897956416, 166928477576183232, -5025951756411376, 81912376717587440, -26830961366320448, 4245130510384960, -441940262701536, 32639101878240, -1730697554880, 65245943232, -1606368996, 19131876]

def pe : List Int := [-8503056, 1788476112, -97953945408, 2161682354880, -17436643194816, -27394767324864, 372923898398912, 10562939893122752, -62847617905694720, -245774861210616704, 388517005704082368, 2577117034733419968, -2507044332689500608, -49016867396759524032, -167632786186068371520, -253545061414581426752, -130406243187554789792, 130406243187554789792, 253545061414581426752, 167632786186068371520, 49016867396759524032, 2507044332689500608, -2577117034733419968, -388517005704082368, 245774861210616704, 62847617905694720, -10562939893122752, -372923898398912, 27394767324864, 17436643194816, -2161682354880, 97953945408, -1788476112, 8503056]

def rab : List Int := [-14348907, 1536395931, -58337892576, 863828608320, 1242087188616, -190448038325160, 2109847570508160, -6989862890822688, -10376669383455492, 35309583765175716, 107706597887791584, 1386974138517315072, 6504810467509655640, 17934071176191146760, 36474891336321600960, 72365891591993076000, 63611549251759471662, -63611549251759471662, -72365891591993076000, -36474891336321600960, -17934071176191146760, -6504810467509655640, -1386974138517315072, -107706597887791584, -35309583765175716, 10376669383455492, 6989862890822688, -2109847570508160, 190448038325160, -1242087188616, -863828608320, 58337892576, -1536395931, 14348907]

def rac : List Int := [-19131876, 2716017804, -123310478304, 2385588861216, -16170554548224, -74336225484672, 1193124094725536, -268185582504800, -13007525380257040, -32698392531676368, -176097850758016608, -1028602268417675616, -1969669347064677312, -6106336607393196096, -29397240922890176736, -57378565803847768544, -136917001258315037944, -347825674110116363864, -355417264719608194464, -150667378084631713440, -63205379887782606720, -26923641262268384256, -3023466012588979488, -439995764732999712, -178962679348790608, 110411528871152368, 860304614465504, -3001135676922144, 245515665114432, 11500198575552, -2800423126944, 175287035232, -5035934916, 57395628]

def rad : List Int := [9565938, -356774058, -6634693152, 657931644576, -18654728925456, 306559851165648, -3026571046290784, 13711540199140576, 7745813386653944, -103317560062027800, -391511046533599776, -3802550545452305760, -14979290282083988592, -41974478959775489616, -102347023595533378656, -202110348987833920544, -264140099761833981268, -220602575606597420540, -210685481535622042464, -77717595411988511520, -27337237535400313200, -13914020327249072976, -249517735554349344, -224582568957416544, -108343511818439176, 89658190104241384, -13119421167179872, 1218559464094176, -135380411535888, 13984372952784, -1072765910304, 58611250080, -1963143054, 28697814]

def rae : List Int := [6377292, 379566972, -36303850080, 672637242528, 3286601402112, -215245446738048, 2091321326824736, -5844628615842272, -5933068819033936, 128729071461609456, -665096149114677984, -3285986156550179808, -13258750769234971584, -55249197187976938560, -131795518027190923104, -243877331596394063456, -366884824993060363096, -313688294195317158968, -107454291612009541920, 14950195657675774944, 26369810547576645504, 10015328051019971328, 3517407957085933920, 763370611012064352, -116992053151831696, -49081677579952976, -3489278932435360, 2517815610588000, -228851395768512, -1464914963520, 1365733071072, -85687499808, 2177490924, -19131876]

def rbc : List Int := [-57395628, 5035934916, -175287035232, 2800423126944, -11500198575552, -245515665114432, 3001135676922144, -860304614465504, -110411528871152368, 178962679348790608, 439995764732999712, 3023466012588979488, 26923641262268384256, 63205379887782606720, 150667378084631713440, 355417264719608194464, 347825674110116363864, 136917001258315037944, 57378565803847768544, 29397240922890176736, 6106336607393196096, 1969669347064677312, 1028602268417675616, 176097850758016608, 32698392531676368, 13007525380257040, 268185582504800, -1193124094725536, 74336225484672, 16170554548224, -2385588861216, 123310478304, -2716017804, 19131876]

def rbd : List Int := [-28697814, 1963143054, -58611250080, 1072765910304, -13984372952784, 135380411535888, -1218559464094176, 13119421167179872, -89658190104241384, 108343511818439176, 224582568957416544, 249517735554349344, 13914020327249072976, 27337237535400313200, 77717595411988511520, 210685481535622042464, 220602575606597420540, 264140099761833981268, 202110348987833920544, 102347023595533378656, 41974478959775489616, 14979290282083988592, 3802550545452305760, 391511046533599776, 103317560062027800, -7745813386653944, -13711540199140576, 3026571046290784, -306559851165648, 18654728925456, -657931644576, 6634693152, 356774058, -9565938]

def rbe : List Int := [-19131876, 2177490924, -85687499808, 1365733071072, -1464914963520, -228851395768512, 2517815610588000, -3489278932435360, -49081677579952976, -116992053151831696, 763370611012064352, 3517407957085933920, 10015328051019971328, 26369810547576645504, 14950195657675774944, -107454291612009541920, -313688294195317158968, -366884824993060363096, -243877331596394063456, -131795518027190923104, -55249197187976938560, -13258750769234971584, -3285986156550179808, -665096149114677984, 128729071461609456, -5933068819033936, -5844628615842272, 2091321326824736, -215245446738048, 3286601402112, 672637242528, -36303850080, 379566972, 6377292]

def rcd : List Int := [38263752, -3238247160, 120511188288, -2620838140992, 36101186027136, -285327601148160, 434008895580224, 13052617356581568, -93495850298630496, 110780299066785824, 140492770168177728, -180472279398232896, 13397397726649555968, 28186225423452607104, 76154681679917020992, 224186874114296234944, 248380091578542027888, 248380091578542027888, 224186874114296234944, 76154681679917020992, 28186225423452607104, 13397397726649555968, -180472279398232896, 140492770168177728, 110780299066785824, -93495850298630496, 13052617356581568, 434008895580224, -285327601148160, 36101186027136, -2620838140992, 120511188288, -3238247160, 38263752]

def rce : List Int := [25509168, -3515541264, 158583044160, -2976074685504, 15294752185536, 218264032042560, -2486356988440000, -3331566973824576, 87771602899189632, 70054070240568320, -762843871941647040, -3723463886051817792, -10897419882193806144, -21641076749306109888, -325465412104965312, 177691561289941344448, 449802280383382605408, 449802280383382605408, 177691561289941344448, -325465412104965312, -21641076749306109888, -10897419882193806144, -3723463886051817792, -762843871941647040, 70054070240568320, 87771602899189632, -3331566973824576, -2486356988440000, 218264032042560, 15294752185536, -2976074685504, 158583044160, -3515541264, 25509168]

def rde : List Int := [-12754584, 958483368, -36591694272, 937704371904, -17116438624128, 225832810464000, -2122779948972736, 12665474522102208, -32756856500202720, -81791088550346080, 664569410044260672, 3492042085516063680, 14140842600408806400, 50520463389706402944, 117170787781620113472, 173640061918462260928, 230770838804994916656, 230770838804994916656, 173640061918462260928, 117170787781620113472, 50520463389706402944, 14140842600408806400, 3492042085516063680, 664569410044260672, -81791088550346080, -32756856500202720, 12665474522102208, -2122779948972736, 225832810464000, -17116438624128, 937704371904, -36591694272, 958483368, -12754584]

theorem check_ab : identity den pa pb rab := by
  unfold identity
  decide +kernel

theorem check_ac : identity den pa pc rac := by
  unfold identity
  decide +kernel

theorem check_ad : identity den pa pd rad := by
  unfold identity
  decide +kernel

theorem check_ae : identity den pa pe rae := by
  unfold identity
  decide +kernel

theorem check_bc : identity den pb pc rbc := by
  unfold identity
  decide +kernel

theorem check_bd : identity den pb pd rbd := by
  unfold identity
  decide +kernel

theorem check_be : identity den pb pe rbe := by
  unfold identity
  decide +kernel

theorem check_cd : identity den pc pd rcd := by
  unfold identity
  decide +kernel

theorem check_ce : identity den pc pe rce := by
  unfold identity
  decide +kernel

theorem check_de : identity den pd pe rde := by
  unfold identity
  decide +kernel

end Dujella.Family

/- Parameters -/

namespace Dujella

/-- P holds for every sufficiently large rational. -/
def EventuallyQ (P : Rat → Prop) : Prop :=
  ∃ b : Rat, ∀ x : Rat, b < x → P x

theorem EventuallyQ.and {P Q : Rat → Prop} (h : EventuallyQ P) (k : EventuallyQ Q) :
    EventuallyQ (fun x => P x ∧ Q x) := by
  obtain ⟨b,hb⟩ := h
  obtain ⟨c,hc⟩ := k
  rcases (@Rat.le_total b c) with h | h
  · exact ⟨c, fun x hx => ⟨hb x (by grind), hc x hx⟩⟩
  · exact ⟨b, fun x hx => ⟨hb x hx, hc x (by grind)⟩⟩

theorem EventuallyQ.witness {P : Rat → Prop} (h : EventuallyQ P) : ∃ x, P x := by
  obtain ⟨b,hb⟩ := h
  exact ⟨b+1,hb _ (by grind)⟩

theorem EventuallyQ.imp {P Q : Rat → Prop} (h : EventuallyQ P)
    (k : ∀ x, P x → Q x) : EventuallyQ Q := by
  obtain ⟨b,hb⟩ := h
  exact ⟨b,fun x hx => k x (hb x hx)⟩

/-- Polynomial of degree at most n in Horner form. -/
inductive Horner : Nat → (Rat → Rat) → Prop
  | const (c : Rat) : Horner 0 (fun _ => c)
  | step {n : Nat} {f : Rat → Rat} (a : Rat) (h : Horner n f) :
      Horner (n+1) (fun x => a + x * f x)

variable {f g : Rat → Rat} {n m : Nat}

theorem Horner.scale (h : Horner n f) (c : Rat) :
    Horner n (fun x => c * f x) := by
  induction h with
  | const a => exact .const _
  | @step n f a h ih =>
    have eq : (fun x => c * (a + x * f x)) = (fun x => c*a + x*(c*f x)) := by
      funext; grind
    rw [eq]
    exact .step _ ih

theorem Horner.shift (h : Horner n f) (c : Rat) :
    Horner n (fun x => c + f x) := by
  cases h with
  | const a => exact .const _
  | step a h => simp only [← Rat.add_assoc]; exact .step _ h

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

theorem Horner.nonzero (h : Horner n f) (h0 : f 0 ≠ 0) :
    EventuallyQ (fun x => f x ≠ 0) := by
  induction n generalizing f with
  | zero =>
    cases h with
    | const c => exact ⟨0,fun _ _ => h0⟩
  | succ n ih =>
    by_cases hr : ∃ r, f r = 0
    · obtain ⟨r,hr⟩ := hr
      obtain ⟨d,hd,he⟩ := h.diff r
      have hdz : d 0 ≠ 0 := by
        have := he 0
        grind
      have hx : EventuallyQ (fun x => x ≠ r) := ⟨r,fun _ h => Rat.ne_of_gt h⟩
      apply ((ih hd hdz).and hx).imp
      intro x H
      have := he x
      grind
    · exact ⟨0,fun x _ e => hr ⟨x,e⟩⟩

def PolyQ (f : Rat → Rat) : Prop := ∃ n, Horner n f

theorem PolyQ.sub (hf : PolyQ f) (hg : PolyQ g) : PolyQ (fun x => f x - g x) := by
  obtain ⟨n,hn⟩ := hf
  obtain ⟨m,hm⟩ := hg
  induction hn generalizing m g with
  | const a =>
    have eq : (fun x => a - g x) = (fun x => a + (-1)*g x) := by funext; grind
    rw [eq]
    exact ⟨_,(hm.scale (-1)).shift a⟩
  | @step n f a h ih =>
    cases hm with
    | const b =>
      have eq : (fun x => a+x*f x-b) = (fun x => (a-b)+x*f x) := by funext; grind
      rw [eq]
      exact ⟨_,.step _ h⟩
    | @step m g b k =>
      obtain ⟨j,hj⟩ := ih m k
      have eq : (fun x => a+x*f x-(b+x*g x)) = (fun x => a-b+x*(f x-g x)) := by funext; grind
      rw [eq]
      exact ⟨_,.step _ hj⟩

theorem PolyQ.ne (hf : PolyQ f) (hg : PolyQ g) (h : f 0 ≠ g 0) :
    EventuallyQ (fun x => f x ≠ g x) := by
  obtain ⟨_,hd⟩ := hf.sub hg
  exact (hd.nonzero (by grind)).imp (by intro x hx; grind)

end Dujella

/- Problem 5.8 -/

namespace Dujella

def DqSquare (q x y : Rat) : Prop := ∃ r : Rat, x*y+q = r*r

/-- Five distinct nonzero rationals with all ten products increased by q squares in ℚ. The entries may have either sign. -/
def D5 (q a b c d e : Rat) : Prop :=
  [0,a,b,c,d,e].Nodup ∧
  DqSquare q a b ∧ DqSquare q a c ∧ DqSquare q a d ∧ DqSquare q a e ∧
  DqSquare q b c ∧ DqSquare q b d ∧ DqSquare q b e ∧
  DqSquare q c d ∧ DqSquare q c e ∧ DqSquare q d e

theorem EventuallyQ.all {α : Type} {P : α → Rat → Prop} (l : List α)
    (h : ∀ a ∈ l, EventuallyQ (P a)) :
    EventuallyQ (fun u => ∀ a ∈ l, P a u) := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons a l ih =>
    have ha := h a (by simp)
    have hb := ih (fun b hb => h b (by simp [hb]))
    apply (ha.and hb).imp
    intro u hu
    simpa only [List.forall_mem_cons] using hu

namespace Family

def num (q : Rat) (p : List Int) (u : Rat) := ev (q*u*u) p
def divisor (q u : Rat) := u * num q den u
def value (q : Rat) (p : List Int) (u : Rat) := num q p u / divisor q u

theorem poly_num (q : Rat) (p : List Int) : PolyQ (num q p) := by
  induction p with
  | nil =>
    have h : num q [] = fun _ => 0 := rfl
    rw [h]; exact ⟨_, .const _⟩
  | cons a p ih =>
    obtain ⟨n,h⟩ := ih
    have eq : num q (a :: p) = (fun u => (a : Rat) + u * (0 + u * (q * num q p u))) := by
      funext u
      unfold num
      rw [ev]
      grind
    rw [eq]
    exact ⟨_, .step _ (.step _ (h.scale q))⟩

theorem num_zero (q : Rat) (p : List Int) : num q p 0 = (p.headD 0 : Int) := by
  cases p <;> simp [num, ev, List.headD, Rat.add_zero]

theorem separated (q : Rat) (l : List (List Int))
    (h : (l.map (fun p => p.headD 0)).Nodup) :
    EventuallyQ (fun u => (l.map (fun p => num q p u)).Nodup) := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons a l ih =>
    rw [List.map_cons, List.nodup_cons] at h
    have ha : EventuallyQ (fun u => ∀ b ∈ l, num q a u ≠ num q b u) := by
      apply EventuallyQ.all
      intro b hb
      apply (poly_num q a).ne (poly_num q b)
      rw [num_zero, num_zero, Ne, Rat.intCast_inj]
      exact fun he => h.1 (List.mem_map.mpr ⟨b,hb,he.symm⟩)
    apply (ha.and (ih h.2)).imp
    intro u hu
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_,hu.2⟩
    intro he
    obtain ⟨b,hb,hba⟩ := List.mem_map.mp he
    exact hu.1 b hb hba.symm

theorem divisor_ok (q : Rat) : EventuallyQ (fun u => divisor q u ≠ 0) := by
  have hn : num q den 0 ≠ 0 := by rw [num_zero]; decide +kernel
  obtain ⟨_,hp⟩ := poly_num q den
  have hu : EventuallyQ (fun u => u ≠ 0) := ⟨0,fun _ h => Rat.ne_of_gt h⟩
  apply (hu.and (hp.nonzero hn)).imp
  intro u h
  unfold divisor
  grind

theorem distinct (q : Rat) : EventuallyQ (fun u =>
    [0,value q pa u,value q pb u,value q pc u,value q pd u,value q pe u].Nodup) := by
  have hs := separated q [[],pa,pb,pc,pd,pe] (by decide +kernel)
  apply (hs.and (divisor_ok q)).imp
  intro u hu
  have hd := hu.2
  have inj : ∀ x y : Rat, x ≠ y → x / divisor q u ≠ y / divisor q u := by
    intro x y hn he
    have h := congrArg (· * divisor q u) he
    dsimp only at h
    rw [Rat.div_mul_cancel hd, Rat.div_mul_cancel hd] at h
    exact hn h
  have h := List.Pairwise.map (fun x => x / divisor q u) (S := Ne) inj hu.1
  have hz : num q [] u / divisor q u = 0 := by
    change (0 : Rat) / divisor q u = 0
    rw [Rat.div_def, Rat.zero_mul]
  simp only [List.map_cons,List.map_nil,hz] at h
  exact h

private theorem scale {a b r q u d : Rat} (h : a*b + q*u*u*d*d = r*r)
    (hd : u*d ≠ 0) : DqSquare q (a/(u*d)) (b/(u*d)) := by
  refine ⟨r/(u*d), ?_⟩
  have hh : a*b + q*(u*d)*(u*d) = r*r := by grind
  generalize u*d = v at hh hd ⊢
  have ha := Rat.div_mul_cancel (a := a) hd
  have hb := Rat.div_mul_cancel (a := b) hd
  have hr := Rat.div_mul_cancel (a := r) hd
  grind

theorem pair {p s r : List Int} (h : identity den p s r) {q u : Rat}
    (hd : divisor q u ≠ 0) : DqSquare q (value q p u) (value q s u) :=
  scale (q := q) (u := u) (specialize h (q*u*u)) hd

theorem valid (q : Rat) : EventuallyQ (fun u =>
    D5 q (value q pa u) (value q pb u) (value q pc u) (value q pd u) (value q pe u)) := by
  apply ((distinct q).and (divisor_ok q)).imp
  intro u hu
  exact ⟨hu.1, pair check_ab hu.2, pair check_ac hu.2, pair check_ad hu.2,
    pair check_ae hu.2, pair check_bc hu.2, pair check_bd hu.2, pair check_be hu.2,
    pair check_cd hu.2, pair check_ce hu.2, pair check_de hu.2⟩

end Family

theorem problem_5_8 (q : Rat) : ∃ a b c d e : Rat, D5 q a b c d e := by
  obtain ⟨u,h⟩ := (Family.valid q).witness
  exact ⟨_,_,_,_,_,h⟩

#print axioms problem_5_8
end Dujella

/- Problem 5.9 -/

namespace Dujella
namespace Family

/-- For fixed y, clearing the denominator gives a polynomial nonzero at u = 0, since the denominator has a factor u. -/
theorem avoids (q : Rat) (p : List Int) (hp : p.headD 0 ≠ 0) (y : Rat) :
    EventuallyQ (fun u => value q p u ≠ y) := by
  have hpoly : PolyQ (fun u => y * divisor q u) := by
    obtain ⟨n,hn⟩ := poly_num q den
    have eq : (fun u => y * divisor q u) = (fun u => 0 + u * (y * num q den u)) := by
      funext u
      unfold divisor
      grind
    rw [eq]
    exact ⟨_, .step _ (hn.scale y)⟩
  have hn : num q p 0 ≠ y * divisor q 0 := by
    rw [num_zero]
    simp only [divisor, Rat.zero_mul, Rat.mul_zero, Ne, Rat.intCast_eq_zero_iff]
    exact hp
  apply (((poly_num q p).ne hpoly hn).and (divisor_ok q)).imp
  intro u h he
  have hx : num q p u / divisor q u * divisor q u = y * divisor q u :=
    congrArg (· * divisor q u) he
  rw [Rat.div_mul_cancel h.2] at hx
  exact h.1 hx

theorem avoids_list (q : Rat) (p : List Int) (hp : p.headD 0 ≠ 0) (l : List Rat) :
    EventuallyQ (fun u => value q p u ∉ l) := by
  have h : EventuallyQ (fun u => ∀ y ∈ l, value q p u ≠ y) :=
    EventuallyQ.all l (fun y _ => avoids q p hp y)
  exact h.imp fun _ hu hm => hu _ hm rfl

end Family
open Family

/-- Ordered representation used during the construction. -/
structure Quint (q : Rat) where
  a : Rat
  b : Rat
  c : Rat
  d : Rat
  e : Rat
  ok : D5 q a b c d e

def Quint.entries {q : Rat} (t : Quint q) : List Rat := [t.a,t.b,t.c,t.d,t.e]

theorem fresh (q : Rat) (l : List Rat) :
    ∃ t : Quint q, ∀ x ∈ t.entries, x ∉ l := by
  have h := (valid q).and ((avoids_list q pa (by decide +kernel) l).and
    ((avoids_list q pb (by decide +kernel) l).and
    ((avoids_list q pc (by decide +kernel) l).and
    ((avoids_list q pd (by decide +kernel) l).and
     (avoids_list q pe (by decide +kernel) l)))))
  obtain ⟨u,hu,ha,hb,hc,hd,he⟩ := h.witness
  refine ⟨⟨_,_,_,_,_,hu⟩, ?_⟩
  simp only [Quint.entries, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true]
  exact ⟨ha,hb,hc,hd,he⟩

noncomputable def pick (q : Rat) (l : List Rat) : Quint q :=
  Classical.choose (fresh q l)

noncomputable def used (q : Rat) : Nat → List Rat
  | 0 => []
  | n+1 => (pick q (used q n)).entries ++ used q n

def IsQuintuple (q : Rat) (S : Rat → Prop) : Prop :=
  ∃ a b c d e : Rat, D5 q a b c d e ∧
    ∀ x : Rat, S x ↔ x = a ∨ x = b ∨ x = c ∨ x = d ∨ x = e

/-- The output is an unordered set given by a membership predicate. -/
def memberAt (q : Rat) (n : Nat) (x : Rat) : Prop :=
  x ∈ (pick q (used q n)).entries

theorem earlier {q : Rat} {i j : Nat} {x : Rat}
    (h : i < j) (hi : memberAt q i x) : x ∈ used q j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [used, List.mem_append]
    by_cases hij : i = j
    · subst j; exact .inl hi
    · exact .inr (ih (by omega))

theorem separate {q : Rat} {i j : Nat} {x : Rat} (h : i ≠ j)
    (hi : memberAt q i x) (hj : memberAt q j x) : False := by
  rcases Nat.lt_or_gt_of_ne h with hlt | hgt
  · exact Classical.choose_spec (fresh q (used q j)) x hj (earlier hlt hi)
  · exact Classical.choose_spec (fresh q (used q i)) x hi (earlier hgt hj)

/-- An infinite sequence of pairwise disjoint sets. -/
theorem problem_5_9 (q : Rat) :
    ∃ F : Nat → Rat → Prop,
      (∀ i, IsQuintuple q (F i)) ∧
      (∀ i j, i ≠ j → F i ≠ F j) ∧
      (∀ i j, i ≠ j → ∀ x, F i x → ¬ F j x) := by
  refine ⟨memberAt q, ?_, ?_, fun _ _ h _ hi hj => separate h hi hj⟩
  · intro i
    let t := pick q (used q i)
    refine ⟨t.a,t.b,t.c,t.d,t.e,t.ok,?_⟩
    intro x
    simp [memberAt,Quint.entries,t]
  · intro i j hij heq
    let x := (pick q (used q i)).a
    have hi : memberAt q i x := by simp [memberAt,Quint.entries,x]
    have hj : memberAt q j x := by rw [← heq]; exact hi
    exact separate hij hi hj

#print axioms problem_5_9
end Dujella

/- Statement checks -/

/- Direct square conditions on pairs of entries in a list of length five. -/
namespace Dujella

private theorem every_pair {q : Rat} {l : List Rat} (h : l.Pairwise (DqSquare q)) :
    ∀ x ∈ l, ∀ y ∈ l, x ≠ y → ∃ r : Rat, x*y+q = r^2 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.pairwise_cons.mp h
    intro x hx y hy hxy
    rcases List.mem_cons.mp hx with rfl | hxl
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact False.elim (hxy rfl)
      · obtain ⟨r,hr⟩ := ha y hy
        exact ⟨r, by grind⟩
    · rcases List.mem_cons.mp hy with rfl | hy
      · obtain ⟨r,hr⟩ := ha x hxl
        exact ⟨r, by grind⟩
      · exact ih hl x hxl y hy hxy

/-- Expanded statement independent of the abbreviations D5 and IsQuintuple. -/
def Conditions (q : Rat) (l : List Rat) : Prop :=
  l.length = 5 ∧ l.Nodup ∧ 0 ∉ l ∧
  ∀ x ∈ l, ∀ y ∈ l, x ≠ y → ∃ r : Rat, x*y + q = r^2

private theorem translate {q a b c d e : Rat} (h : D5 q a b c d e) :
    Conditions q [a,b,c,d,e] := by
  obtain ⟨hnd,hab,hac,had,hae,hbc,hbd,hbe,hcd,hce,hde⟩ := h
  obtain ⟨hn,hd⟩ := List.nodup_cons.mp hnd
  refine ⟨rfl,hd,hn,every_pair ?_⟩
  simp only [List.pairwise_cons, List.forall_mem_cons, List.Pairwise.nil,
    List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨⟨hab,hac,had,hae⟩,⟨hbc,hbd,hbe⟩,⟨hcd,hce⟩,hde⟩

theorem audit_5_8 (q : Rat) : ∃ l, Conditions q l := by
  obtain ⟨a,b,c,d,e,h⟩ := problem_5_8 q
  exact ⟨_,translate h⟩

theorem audit_5_9 (q : Rat) :
    ∃ F : Nat → List Rat,
      (∀ i, Conditions q (F i)) ∧
      (∀ i j, i ≠ j → ∀ x ∈ F i, x ∉ F j) := by
  obtain ⟨S,hS,_,hdis⟩ := problem_5_9 q
  have h : ∀ i, ∃ l, Conditions q l ∧ ∀ x, x ∈ l ↔ S i x := by
    intro i
    obtain ⟨a,b,c,d,e,hq,heq⟩ := hS i
    refine ⟨_, translate hq, ?_⟩
    intro x
    simp [heq]
  refine ⟨fun i => Classical.choose (h i), fun i => (Classical.choose_spec (h i)).1, ?_⟩
  intro i j hij x hi hj
  exact hdis i j hij x (((Classical.choose_spec (h i)).2 x).mp hi)
    (((Classical.choose_spec (h j)).2 x).mp hj)

#print axioms audit_5_8
#print axioms audit_5_9

end Dujella
