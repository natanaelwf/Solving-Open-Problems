import Cover82
import Lift82
import Residues82

noncomputable section
namespace F82

set_option maxHeartbeats 500000
variable {m n z v u : ℤ}

lemma exclude_n (hm : 0<m) (hodd : ¬2 ∣ m) (hcop : IsCoprime m n)
    (hzn : z ≠ 0) (hu : u^2=4*m^2-13*m*n+8*n^2)
    (hv : v^2=m^2+7*m*n+2*n^2) (hz : z^2=m^2-2*n^2) : n=0 := by
  by_contra hn
  have h32 := div32 hodd hu hv hz
  obtain ⟨hv',t,c,ht,hc,he⟩ := orient_u hodd h32 hu hv
  obtain ⟨a,ha,l,hl,hw⟩ := decomp32 h32 hn
  obtain ⟨y,hy⟩ := lift_pair hcop hm hzn hv' hv hz
  obtain ⟨d,hd,hf⟩ := lift_odd_div hc hl
  have hm' : (m:K) ≠ 0 := by exact_mod_cast hm.ne'
  have hq : (t:K)^2 = 4*(m:K)^2-13*m*n+8*n^2 := by exact_mod_cast ht.trans hu
  have hn' : (n:K)=4*(2^a*l) := by exact_mod_cast hw
  have ht' : (t:K)+2*m=4*c := by exact_mod_cast he
  apply no_cover (q:=(t:K)/(2*m)) (l:=(l:K)/m) (c:=(c:K)/m) ha
    (fun i => localD (odd_u i hl) (odd_u i hodd)) _ _ _ _
    (fun i => localD (odd_u i hc) (odd_u i hodd)) hd _ hy
  · rw [hn'];ring
  · rw [div_pow,hq]
    field_simp;ring
  · intro i
    have hh : (t:K)/(2*m) = 2*((c:K)/m)-1 := by field_simp;linear_combination ht'
    rw [hh]
    exact ((deep_two i).int.right (localD (odd_u i hc) (odd_u i hodd)).int).sub (deep_one i)
  · field_simp;linear_combination ht'
  · intro i
    rw [div_div_div_cancel_right₀ hm']
    exact hf i

end F82
