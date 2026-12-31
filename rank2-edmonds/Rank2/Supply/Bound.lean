import Rank2.Supply.Point
import Rank2.Supply.License
import Rank2.Supply.Width

/-! Only a real inequality remains. The same height polynomial covers
all dimensions, fields, gauges, and point labels. -/

set_option autoImplicit false
noncomputable section
namespace Rank2.Local.Improve
open Polynomial History
variable {d n p m k w h q b t E j : ℕ} {δ ε : ℝ}

variable {c : Pack} {a : Gear d m k} {l : ℕ}


theorem peak_bound (c : Pack) :
    ∃ H : ℕ[X], ∀ h d m k, c.peak d m k h ≤ H.eval (h+d+m+k) := by
  let L := fun i : ℕ × ℕ × ℕ × ℕ => i.1+i.2.1+i.2.2.1+i.2.2.2
  have hh : Poly L Prod.fst := Poly.basic fun i => by unfold L; omega
  have hd : Poly L (fun i => i.2.1) := Poly.basic fun i => by unfold L; omega
  have hm : Poly L (fun i => i.2.2.1) := Poly.basic fun i => by unfold L; omega
  have hk : Poly L (fun i => i.2.2.2) := Poly.basic fun i => by unfold L; omega
  obtain ⟨H,hH⟩ := ppeak c hd hm hk hh
  exact ⟨H,fun h d m k => hH (h,d,m,k)⟩

theorem Available.wins {H : ℕ[X]} (ha : Available c a δ w)
    (hp : ∀ h d m k, c.peak d m k h ≤ H.eval (h+d+m+k))
    (hw : c.cost δ m n p k w ≤ j) : Wins (program a n p) k j H := by
  apply Improve.wins
  exact fun h hh => ⟨c.rates δ d m k w h,ha.licensed hh,(c.cost_eq ..).le.trans hw,hp h d m k⟩

end Rank2.Local.Improve

