import Ancora113

/-! Nonvanishing for three rows and three columns. The nine square roots are arbitrary and may vanish. -/
namespace D113
variable {K : Type} [Field K]

def det (p q r : Fin 3 → K) :=
  (p 1*q 2-p 2*q 1)*r 0 + (p 2*q 0-p 0*q 2)*r 1 + (p 0*q 1-p 1*q 0)*r 2

lemma minor_ne {a b x y u v r s : K} (hab : a ≠ b) (hxy : x ≠ y)
    (hu : u^2=a*x+1) (hv : v^2=b*x+1) (hr : r^2=a*y+1) (hs : s^2=b*y+1) :
    u*s-v*r ≠ 0 := by
  intro h
  have he := congrArg (fun z => z^2) (sub_eq_zero.mp h)
  change (u*s)^2=(v*r)^2 at he
  rw [mul_pow,mul_pow,hu,hv,hr,hs] at he
  exact mul_ne_zero (sub_ne_zero.mpr hab) (sub_ne_zero.mpr hxy) (by linear_combination he)

lemma coefficients {a b c x y z : K} (hx : a*x^2+b*x+c=0) (hy : a*y^2+b*y+c=0)
    (hz : a*z^2+b*z+c=0) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    a=0 ∧ b=0 ∧ c=0 := by
  have h₁ : a*(x+y)+b = 0 := (mul_eq_zero.mp (show (x-y)*(a*(x+y)+b) = 0
    by linear_combination hx-hy)).resolve_left (sub_ne_zero.mpr hxy)
  have h₂ : a*(x+z)+b = 0 := (mul_eq_zero.mp (show (x-z)*(a*(x+z)+b) = 0
    by linear_combination hx-hz)).resolve_left (sub_ne_zero.mpr hxz)
  have ha := (mul_eq_zero.mp (show (y-z)*a = 0 by linear_combination h₁-h₂)).resolve_left
    (sub_ne_zero.mpr hyz)
  simp only [ha,zero_mul,zero_add] at h₁
  simp only [ha,h₁,zero_mul,zero_add] at hx
  exact ⟨ha,h₁,hx⟩

lemma discr [CharZero K] {a b x y z D P Q : K} (hD : D ≠ 0) (hab : a ≠ b)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : (P*x+Q)^2 = D*(a*x+1)*(b*x+1))
    (hy : (P*y+Q)^2 = D*(a*y+1)*(b*y+1))
    (hz : (P*z+Q)^2 = D*(a*z+1)*(b*z+1)) : False := by
  obtain ⟨h₁,h₂,h₃⟩ := coefficients (a:=P^2-D*a*b) (b:=2*P*Q-D*(a+b)) (c:=Q^2-D)
    (by linear_combination hx) (by linear_combination hy) (by linear_combination hz) hxy hxz hyz
  have he : (D*(a-b))^2 = 0 := by
    linear_combination 4*Q^2*h₁ - (2*P*Q+D*(a+b))*h₂ + 4*D*a*b*h₃
  exact pow_ne_zero 2 (mul_ne_zero hD (sub_ne_zero.mpr hab)) he

lemma relation {a b c u v w x L M N : K} (hu : u^2=a*x+1) (hv : v^2=b*x+1)
    (hw : w^2=c*x+1) (he : L*u+M*v+N*w=0) :
    ((N^2*c-L^2*a-M^2*b)*x+(N^2-L^2-M^2))^2 = (2*L*M)^2*(a*x+1)*(b*x+1) := by
  have h : (L*u+M*v)^2=(N*w)^2 := by rw [eq_neg_of_add_eq_zero_left he,neg_sq]
  have h' : (N^2*c-L^2*a-M^2*b)*x+(N^2-L^2-M^2) = 2*L*M*u*v := by
    linear_combination -h+L^2*hu+M^2*hv-N^2*hw
  rw [h',mul_pow,mul_pow,hu,hv,mul_assoc]

lemma det_ne [CharZero K] {a : Fin 3 → K} (ha : Function.Injective a)
    {x y z : K} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    {p q r : Fin 3 → K} (hp : ∀ i, p i^2 = a i*x+1) (hq : ∀ i, q i^2 = a i*y+1)
    (hr : ∀ i, r i^2 = a i*z+1) : det p q r ≠ 0 := by
  intro h
  let L := p 1*q 2-p 2*q 1
  let M := p 2*q 0-p 0*q 2
  let N := p 0*q 1-p 1*q 0
  have hl : L ≠ 0 := minor_ne (ha.ne (by decide)) hxy (hp 1) (hp 2) (hq 1) (hq 2)
  have hm : M ≠ 0 := minor_ne (ha.ne (by decide)) hxy (hp 2) (hp 0) (hq 2) (hq 0)
  have h₁ : L*p 0+M*p 1+N*p 2 = 0 := by unfold L M N;ring
  have h₂ : L*q 0+M*q 1+N*q 2 = 0 := by unfold L M N;ring
  have h₃ : L*r 0+M*r 1+N*r 2 = 0 := h
  exact discr (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero (by norm_num) hl) hm))
    (ha.ne (by decide)) hxy hxz hyz
    (relation (hp 0) (hp 1) (hp 2) h₁) (relation (hq 0) (hq 1) (hq 2) h₂)
    (relation (hr 0) (hr 1) (hr 2) h₃)

end D113
