import Roots82

noncomputable section
namespace F82

def vec (a b c d : ℚ) : K := ⟨⟨a,c⟩,⟨b,d⟩⟩

def xp := vec (287/2) (-41/2) 0 0
def yp := vec (-1845) 287 (-287) 41
def xq := vec (634775/24) (-297329/72) (-168185/9) (8755/3)
def yq := vec (3710331799/432) (-579455603/432) (-1311792203/216) (204866999/216)
def xr := vec (125091/784) (-16673/784) (-41929/392) (6427/392)
def yr := vec (33065635/10976) (-5262449/10976) (-47113097/21952) (7268179/21952)

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
lemma Pval : yp^2=xp*(xp-e)*(xp-f) := by decide +kernel
lemma Qval : yq^2=xq*(xq-e)*(xq-f) := by decide +kernel
lemma Rval : yr^2=xr*(xr-e)*(xr-f) := by decide +kernel
lemma Pgam : xp*xq ≃₂ inc gam :=
  ⟨vec (6187/6) (-323/2) (-2943/4) (1385/12),by decide +kernel⟩
lemma PH : (xp-e)*(xq-e) ≃₂ eta*inc a2 :=
  ⟨vec (-4525/12) (673/12) (3305/12) (-493/12),by decide +kernel⟩
lemma neP : yp ≠ 0 := by decide +kernel
lemma neQ : yq ≠ 0 := by decide +kernel
lemma neR : yr ≠ 0 := by decide +kernel

end F82
