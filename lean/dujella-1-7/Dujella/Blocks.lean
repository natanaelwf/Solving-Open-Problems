import Dujella.Words

namespace D17
def scale (d : Nat) (p : Vec) : Vec := (d*p.1,d*p.2)
def content (p : Vec) := p.1.gcd p.2
def tile (d : Nat) (p r : Vec) : Vec :=
  (d*(p.1-1) + r.1 + 1, d*(p.2-1) + r.2 + 1)
def remPair (d : Nat) (p : Vec) : Vec := (p.1 % d,p.2 % d)
def box (d : Nat) (r : Vec) := r.1 < d ∧ r.2 < d
def Period (d : Nat) (P : Vec → Prop) :=
  ∀ u v, remPair d u = remPair d v → (P u ↔ P v)

theorem Pos.content_pos {p : Vec} (hp : Pos p) : 0 < content p :=
  Nat.gcd_pos_of_pos_left _ hp.1
theorem Prim.content_eq {p : Vec} (hp : Prim p) : content p = 1 := hp.2
theorem Pos.scale_pos {p : Vec} (hp : Pos p) {d : Nat} (hd : 0 < d) : Pos (scale d p) :=
  ⟨Nat.mul_pos hd hp.1,Nat.mul_pos hd hp.2⟩
theorem scale_inj {d : Nat} (hd : 0 < d) {p q : Vec} (h : scale d p = scale d q) : p = q := by
  simp only [scale,Prod.mk.injEq] at h
  exact Prod.ext (Nat.eq_of_mul_eq_mul_left hd h.1) (Nat.eq_of_mul_eq_mul_left hd h.2)
theorem scale_content (d : Nat) (p : Vec) : content (scale d p) = d * content p :=
  Nat.gcd_mul_left _ _ _
theorem unscale {d : Nat} {p : Vec} (hp : Pos p) (h : d ∣ content p) :
    ∃ q : Vec, Pos q ∧ scale d q = p := by
  have ha := Nat.mul_div_cancel' (Nat.dvd_trans h (Nat.gcd_dvd_left p.1 p.2))
  have hb := Nat.mul_div_cancel' (Nat.dvd_trans h (Nat.gcd_dvd_right p.1 p.2))
  refine ⟨(p.1/d,p.2/d),?_,Prod.ext ha hb⟩
  constructor
  · change 0 < p.1/d
    apply Nat.pos_of_ne_zero
    intro hh
    rw [hh,Nat.mul_zero] at ha
    exact (Nat.ne_of_gt hp.1) ha.symm
  · change 0 < p.2/d
    apply Nat.pos_of_ne_zero
    intro hh
    rw [hh,Nat.mul_zero] at hb
    exact (Nat.ne_of_gt hp.2) hb.symm
theorem primitive_part {p : Vec} (hp : Pos p) :
    ∃ q : Vec, Prim q ∧ scale (content p) q = p := by
  obtain ⟨q,hq,he⟩ := unscale hp (Nat.dvd_refl (content p))
  refine ⟨q,⟨hq,?_⟩,he⟩
  apply Nat.eq_of_mul_eq_mul_left hp.content_pos
  change content p * content q = content p * 1
  rw [← scale_content,he,Nat.mul_one]

theorem rem_scale {d : Nat} {u v : Vec} (h : remPair d u = remPair d v) (k : Nat) :
    remPair d (scale k u) = remPair d (scale k v) := by
  simp only [remPair,scale,Prod.mk.injEq] at *
  constructor
  · rw [Nat.mul_mod,Nat.mul_mod k v.1 d,h.1]
  · rw [Nat.mul_mod,Nat.mul_mod k v.2 d,h.2]

theorem Period.scaled {d : Nat} {P : Vec → Prop} (hp : Period d P) (k : Nat) :
    Period d (fun p => P (scale k p)) := fun _ _ h => hp _ _ (rem_scale h k)

theorem rem_tile (d : Nat) (p r : Vec) :
    remPair d (tile d p r) = remPair d (r.1+1,r.2+1) := by
  simp only [remPair,tile,Nat.add_assoc,Nat.mul_add_mod_self_left]

theorem tile_pos (d : Nat) (p r : Vec) : Pos (tile d p r) :=
  ⟨Nat.succ_pos _, Nat.succ_pos _⟩

theorem tile_le {d : Nat} {p r : Vec} (hp : Pos p) (hr : box d r) :
    (tile d p r).1 ≤ (scale d p).1 ∧ (tile d p r).2 ≤ (scale d p).2 := by
  simp only [tile,scale]
  have h (a : Nat) (ha : 0 < a) : d*a = d*(a-1)+d := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel ha]
  rw [h _ hp.1,h _ hp.2]
  unfold box at hr
  omega

theorem tile_inj {d : Nat} {p q r s : Vec} (hp : Pos p) (hq : Pos q)
    (hr : box d r) (hs : box d s) (he : tile d p r = tile d q s) :
    p = q ∧ r = s := by
  have hd := Nat.lt_of_le_of_lt (Nat.zero_le _) hr.1
  have aux {a b u v : Nat} (ha : 0 < a) (hb : 0 < b) (hu : u < d) (hv : v < d)
      (h : d*(a-1)+u+1 = d*(b-1)+v+1) : a=b ∧ u=v := by
    have he := Nat.add_right_cancel h
    have hh := congrArg (· % d) he
    simp only [Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt hu,Nat.mod_eq_of_lt hv] at hh
    rw [hh] at he
    have := Nat.eq_of_mul_eq_mul_left hd (Nat.add_right_cancel he)
    omega
  simp only [tile,Prod.mk.injEq] at he
  have h1 := aux hp.1 hq.1 hr.1 hs.1 he.1
  have h2 := aux hp.2 hq.2 hr.2 hs.2 he.2
  exact ⟨Prod.ext h1.1 h2.1, Prod.ext h1.2 h2.2⟩

end D17
