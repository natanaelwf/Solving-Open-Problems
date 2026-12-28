import Teste44
import Dujella44
/-! If two rows meet, advancing the smaller term cannot pass the indices of their first meeting. -/
namespace D44.Cert
set_option maxHeartbeats 900000
variable {p q c z v : ℤ} {i j n A B : ℕ} {U V : ℕ → ℤ}

lemma next_sep (a b n x u y w : ℕ) :
    sep a b (n+1) x u y w =
    if y ≤ x then
      if y = x then false else sep a b n x u w (b*w-y)
    else sep a b n u (a*u-x) y w := by
  simp only [sep, Bool.cond_eq_ite,Nat.ble_eq,Nat.beq_eq]
  rfl

lemma row_pos (r : Row p c z v 0 i U) {k : ℕ} (hk : 0<k) : 0<U k := by
  obtain _|k := k
  · omega
  exact (r.hp.trans r.pc).trans (r.inc k).2.1

lemma row_next (r : Row p c z v 0 i U) (hA : (A:ℤ)=2+4*p*c) {k : ℕ} (hk : 0<k) :
    A*(U (k+1)).toNat-(U k).toNat=(U (k+2)).toNat := by
  rw [←Int.toNat_sub, Nat.cast_mul,hA,Int.toNat_of_nonneg (row_pos r (by omega)).le,
    Int.toNat_of_nonneg (row_pos r hk).le,←r.recu]

lemma merge (r : Row p c z v 0 i U) (s : Row q c z v 0 j V)
    (hA : (A:ℤ)=2+4*p*c) (hB : (B:ℤ)=2+4*q*c) {k l : ℕ}
    (hk : 0<k) (hl : 0<l) (ki : k≤ i) (lj : l≤ j) (hn : i+j < n+k+l) :
    sep A B n (U k).toNat (U (k+1)).toNat (V l).toNat (V (l+1)).toNat = false := by
  induction n generalizing k l with
  | zero => omega
  | succ n ih =>
    have L : U k ≤ z := (r.mono.monotone ki).trans_eq r.last
    have R : V l ≤ z := (s.mono.monotone lj).trans_eq s.last
    have hU := row_pos r hk
    have hV := row_pos s hl
    rw [next_sep]
    split
    · split
      · rfl
      · have lt : l<j := by have := s.last;by_contra! H;have : l=j := by omega
                            subst l;omega
        rw [row_next s hB hl]
        exact ih hk (l:=l+1) (by omega) ki lt (by omega)
    · have lt : k< i := by have := r.last;by_contra! H;have : k=i := by omega
                           subst k;omega
      rw [row_next r hA hk]
      exact ih (k:=k+1) (by omega) hl lt lj (by omega)

theorem start_data (r : Row p c z v 0 i U) :
    let x := Nat.sqrt (p.toNat*c.toNat+1)
    p.toNat ≤ x ∧ U 1 = v + 2*c*(p*v+x) := by
  obtain ⟨s,f⟩ := hasInit r
  have hp := r.hp
  have hc := hp.trans r.pc
  have hs := f.1
  have e : s^2=p*c+1 := by simpa using f.2.1
  have eq : p.toNat*c.toNat+1=s.toNat^2 := by
    zify
    rw [Int.toNat_of_nonneg hp.le,Int.toNat_of_nonneg hc.le,Int.toNat_of_nonneg hs.le,e]
  dsimp only
  rw [eq,Nat.sqrt_eq',Int.toNat_of_nonneg hs.le]
  have g : p<s := by nlinarith [r.pc]
  exact ⟨by omega,f.2.2⟩

theorem start_plus (r : Row p c z 1 0 i U) (hA : (A:ℤ)=2+4*p*c) :
    let x := 2*c.toNat*(p.toNat+Nat.sqrt (p.toNat*c.toNat+1))+1
    x=(U 1).toNat ∧ A*x-1=(U 2).toNat := by
  have hp := r.hp
  have hc := hp.trans r.pc
  dsimp only
  have t := (start_data r).2
  have e : 2*c.toNat*(p.toNat+Nat.sqrt (p.toNat*c.toNat+1))+1=(U 1).toNat := by
    zify
    rw [Int.toNat_of_nonneg hp.le,Int.toNat_of_nonneg hc.le,
      Int.toNat_of_nonneg (row_pos r (by decide)).le,t]
    ring
  rw [e]
  refine ⟨rfl,?_⟩
  rw [←Int.toNat_sub, Nat.cast_mul,hA,Int.toNat_of_nonneg (row_pos r (by decide)).le]
  have h := r.recu 0
  rw [r.start] at h
  exact congrArg Int.toNat h.symm

theorem start_minus (r : Row p c z (-1) 0 i U) (hA : (A:ℤ)=2+4*p*c) :
    let x := 2*c.toNat*(Nat.sqrt (p.toNat*c.toNat+1)-p.toNat)-1
    x=(U 1).toNat ∧ A*x+1=(U 2).toNat := by
  have hp := r.hp
  have hc := hp.trans r.pc
  dsimp only
  have t := (start_data r).2
  have e : 2*c.toNat*(Nat.sqrt (p.toNat*c.toNat+1)-p.toNat)-1=(U 1).toNat := by
    rw [←Int.toNat_sub]
    push_cast [Nat.cast_sub (start_data r).1]
    rw [Int.toNat_of_nonneg hp.le,Int.toNat_of_nonneg hc.le,t]
    congr 1
    ring
  rw [e]
  refine ⟨rfl,?_⟩
  have h := r.recu 0
  rw [r.start] at h
  zify
  rw [hA,Int.toNat_of_nonneg (row_pos r (by decide)).le,
    Int.toNat_of_nonneg (row_pos r (by decide)).le,h]
  ring

theorem compare_false (r : Row p c z v 0 i U) (s : Row q c z v 0 j V) (hn : i+j ≤ n) :
    compareBoth p.toNat q.toNat c.toNat n = false := by
  have hp := r.hp
  have hq := s.hp
  have hc := hp.trans r.pc
  have hA : ((2+4*p.toNat*c.toNat:ℕ):ℤ) = 2+4*p*c := by
    push_cast
    rw [Int.toNat_of_nonneg hp.le, Int.toNat_of_nonneg hc.le]
  have hB : ((2+4*q.toNat*c.toNat:ℕ):ℤ) = 2+4*q*c := by
    push_cast
    rw [Int.toNat_of_nonneg hq.le, Int.toNat_of_nonneg hc.le]
  have f := merge r s hA hB (k:=1) (l:=1) (n:=n) (by decide) (by decide) r.index s.index (by omega)
  unfold compareBoth
  dsimp only
  rcases (show v=1 ∨ v= -1 by simpa using r.ev) with rfl|rfl
  · obtain ⟨xx,xx'⟩ := start_plus r hA
    obtain ⟨yy,yy'⟩ := start_plus s hB
    rw [xx',yy',xx,yy,f,Bool.false_and]
  · obtain ⟨xx,xx'⟩ := start_minus r hA
    obtain ⟨yy,yy'⟩ := start_minus s hB
    rw [xx',yy',xx,yy,f,Bool.and_false]

end D44.Cert
