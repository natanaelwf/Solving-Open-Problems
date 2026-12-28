import Conic82

/-! Arithmetic reduction to coprime triples. -/
namespace F82

variable {x y z : ℤ}

def Pattern (x y z : ℤ) : Prop :=
  (|x|=|z| ∧ |y|=3*|z|) ∨ (|x|=3*|z| ∧ |y|=|z|)

lemma scale {a : ℤ} (h : Pattern x y z) : Pattern (a*x) (a*y) (a*z) := by
  unfold Pattern at *
  simp only [abs_mul]
  rcases h with ⟨h1,h2⟩|⟨h1,h2⟩
  · left;rw [h1,h2,mul_left_comm];simp
  · right;rw [h1,h2,mul_left_comm];simp

lemma odd_xy (h : x^4+y^4=82*z^4) (hc : IsCoprime x y) : ¬2∣x ∧ ¬2∣y := by
  have hu : ¬(2:ℤ)∣x ∨ ¬(2:ℤ)∣y := by
    by_contra! hh
    exact Int.prime_two.not_isUnit (hc.isUnit_of_dvd' hh.1 hh.2)
  constructor
  · intro a
    have h4 : 2 ∣ x^4 := a.trans (dvd_pow_self _ (by decide : 4≠0))
    exact hu.elim (fun h => h a) (fun hy => hy (Int.prime_two.dvd_of_dvd_pow (by omega : 2∣y^4)))
  · intro b
    have h4 : 2 ∣ y^4 := b.trans (dvd_pow_self _ (by decide : 4≠0))
    exact hu.elim (fun hx => hx (Int.prime_two.dvd_of_dvd_pow (by omega : 2∣x^4))) (fun h => h b)

def oriented (x y : ℤ) := 3*(x^2+y^2)-10*(x*y)

lemma sign41 (h : x^4+y^4=82*z^4) : 41 ∣ oriented x y ∨ 41 ∣ oriented x (-y) := by
  have hp : Prime (41:ℤ) := Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 41)
  apply hp.dvd_or_dvd
  exact ⟨18*z^4-2*x^2*y^2,by unfold oriented;linear_combination 9*h⟩

lemma copSP (hc : IsCoprime x y) : IsCoprime (x^2+y^2) (x*y) := by
  have hx : IsCoprime (x^2+y^2) x := by
    rw [add_comm,sq x]
    exact (hc.symm.pow_left).add_mul_left_left x
  have hy : IsCoprime (x^2+y^2) y := by
    rw [sq y];exact hc.pow_left.add_mul_left_left y
  exact hx.mul_right hy

lemma arith (h : x^4+y^4=82*z^4) (hc : IsCoprime x y) (hd : 41∣oriented x y) :
    ∃ A L u v : ℤ, 0<A ∧ ¬2∣A ∧ IsCoprime A L ∧
      x^2+y^2=10*A-12*L ∧ x*y=3*A-20*L ∧
      u^2=4*A-13*L ∧ v^2=A+7*L ∧ A^2-8*L^2=z^4 := by
  obtain ⟨hx,hy⟩ := odd_xy h hc
  unfold oriented at hd
  obtain ⟨p,hp⟩ : ∃ p, x=1+2*p := ⟨x/2,by omega⟩
  obtain ⟨q,hq⟩ : ∃ q, y=1+2*q := ⟨y/2,by omega⟩
  have h4 : 4 ∣ 3*(x^2+y^2)-10*(x*y) :=
    ⟨-1-2*p-2*q+3*p^2+3*q^2-10*p*q,by rw [hp,hq];ring⟩
  obtain ⟨L,hL⟩ : ∃ L, 3*(x^2+y^2)-10*(x*y)=164*L :=
    ⟨(3*(x^2+y^2)-10*(x*y))/164,by omega⟩
  obtain ⟨A,hA⟩ : ∃ A, 5*(x^2+y^2)-3*(x*y)=41*A :=
    ⟨(5*(x^2+y^2)-3*(x*y))/41,by omega⟩
  have hS : x^2+y^2=10*A-12*L := by linarith
  have hP : x*y=3*A-20*L := by linarith
  have ha : 0<A := by
    have hx' : x≠0 := by omega
    nlinarith [sq_pos_of_ne_zero hx',sq_nonneg (x-y),sq_nonneg y]
  have ho : ¬2 ∣ A := by
    intro he
    have hxy : 2∣x*y := by omega
    exact (Int.prime_two.dvd_or_dvd hxy).elim hx hy
  have hl : IsCoprime A L := by
    obtain ⟨r,t,hg⟩ := copSP hc
    rw [hS,hP] at hg
    exact ⟨10*r+3*t,-12*r-20*t,by linear_combination hg⟩
  obtain ⟨u,hu⟩ : ∃ u, x+y=2*u := ⟨(x+y)/2,by omega⟩
  obtain ⟨v,hv⟩ : ∃ v, x-y=2*v := ⟨(x-y)/2,by omega⟩
  refine ⟨A,L,u,v,ha,ho,hl,hS,hP,?_,?_,?_⟩
  · have hh := congrArg (·^2) hu
    nlinarith
  · have hh := congrArg (·^2) hv
    nlinarith
  · have hh : (x^2+y^2)^2-2*(x*y)^2=82*z^4 := by linear_combination h
    rw [hS,hP] at hh;linarith

lemma pattern_of {A : ℤ} (hs : x^2+y^2=10*A) (hp : x*y=3*A) (ha : A=z^2) :
    Pattern x y z := by
  have hf : (3*x-y)*(x-3*y)=0 := by linear_combination 3*hs-10*hp
  rw [ha] at hs
  rcases mul_eq_zero.mp hf with h|h
  · have he : y=3*x := by linarith
    rw [he] at hs
    have hh := (sq_eq_sq_iff_abs_eq_abs x z).mp (by linarith)
    exact Or.inl ⟨hh,by rw [he,abs_mul,hh];norm_num⟩
  · have he : x=3*y := by linarith
    rw [he] at hs
    have hh := (sq_eq_sq_iff_abs_eq_abs y z).mp (by linarith)
    exact Or.inr ⟨by rw [he,abs_mul,hh];norm_num,hh⟩
end F82
