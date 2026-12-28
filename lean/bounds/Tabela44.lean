import Tabela44.Faixa000
import Tabela44.Faixa040
import Tabela44.Faixa080
import Tabela44.Faixa120
import Tabela44.Faixa160
import Tabela44.Faixa200
import Tabela44.Faixa240

namespace D44.Cert

theorem all_tests {r s : ℕ} (rs : r<s) (hs : s≤264) : test r s = true := by
  have h : below line 0 = true := rfl
  have h := up_040 h
  have h := up_080 h
  have h := up_120 h
  have h := up_160 h
  have h := up_200 h
  have h := up_240 h
  have h := up_265 h
  have e := item h (show s<265 by omega)
  exact item (f:=fun r => test r s) e rs

#print axioms all_tests
end D44.Cert
