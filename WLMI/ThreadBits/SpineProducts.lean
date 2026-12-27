import WLMI.ThreadBits.DelayHistory
import WLMI.Uniformity.TwinWide

/-! # The second set of checkpoint products used in the near regime -/
noncomputable section
namespace WLMI.ThreadBits.SpineChecks
open WLMI.History WLMI.Height WLMI.Gauss WLMI.MM WLMI.Delay WLMI.Spine
open WLMI.Twin (tree Link Value)
open Product (On fee representation of_scale)
variable {K : Type} [Field K] [DecidableEq K] (C : Machine K)
    {n r u a b h l : ℕ} (W : Supply) (hn : 0 < n)

set_option maxRecDepth 8192
set_option maxHeartbeats 220000

theorem limit {m k n x y b : ℕ} {P : MM.Product K m n k x}
    {A : Tab K m k} {B : Tab K k n} {h : x ≤ y}
    (hp : Product.Charged C b P A B) :
    Product.Charged C b (P.limit h) A B := hp

theorem middle :
    On C (Spine.middle W hn) u (fee C W.A.rule (2*side n) u) := by
  apply representation C _ (Twin.Proofs.WLMI.Spine.middle C.link W hn)
  intro X Y h
  unfold Spine.middle
  generalize dimensions hn = hh
  obtain ⟨_,h₂⟩ := hh
  have hs : 0 < 2*side n := by have := side_pos n; omega
  have hm := h₂.trans (Nat.pow_le_pow_right hs (by decide : 12 ≤ 20))
  apply limit
  exact of_scale C W.A ⟨by decide,by decide,by decide⟩ hs hm h₂ ((inner_le n).trans h₂) h

theorem smallA :
    On C (Spine.smallA W hn) u (fee C W.A.rule (2*side n) u) := by
  apply representation C _ (Twin.Proofs.WLMI.Spine.smallA C.link W hn)
  intro X Y h
  unfold Spine.smallA
  generalize dimensions hn = hh
  obtain ⟨h₁,h₂⟩ := hh
  have hs : 0 < 2*side n := by have := side_pos n; omega
  apply limit
  exact of_scale C W.A ⟨by decide,by decide,by decide⟩ hs ((Nat.le_add_right _ _).trans h₁) h₂ h₂ h

theorem smallB :
    On C (Spine.smallB W hn) u (fee C W.B.rule (2*side n) u) := by
  apply representation C _ (Twin.Proofs.WLMI.Spine.smallB C.link W hn)
  intro X Y h
  unfold Spine.smallB
  generalize dimensions hn = hh
  obtain ⟨h₁,h₂⟩ := hh
  have hs : 0 < 2*side n := by have := side_pos n; omega
  apply limit
  exact of_scale C W.B ⟨by decide,by decide,by decide⟩ hs h₂ h₁ h₂ h

theorem fullB :
    On C (Spine.fullB W hn) u (fee C W.C.rule (2*side n) u) := by
  apply representation C _ (Twin.Proofs.WLMI.Spine.fullB C.link W hn)
  intro X Y h
  unfold Spine.fullB
  generalize dimensions hn = hh
  obtain ⟨h₁,h₂⟩ := hh
  have hs : 0 < 2*side n := by have := side_pos n; omega
  apply limit
  exact of_scale C W.C ⟨by decide,by decide,by decide⟩ hs ((Nat.le_add_right _ _).trans h₁) h₁ h₂ h

def price (C : Machine K) (W : Supply) (n a b : ℕ) :=
  let u := Pending.enlarged C a b
  u+fee C W.A.rule (2*side n) u+fee C W.B.rule (2*side n) u+fee C W.C.rule (2*side n) u

set_option maxHeartbeats 650000

theorem motor {C : Machine K} (L : Laws C) (W : Supply) (hn : 0 < n) (hr : r ≤ n)
    (ha : Spine.Near n r) (h l : ℕ)
    {z : Depot K n} (hz : Pending.Valid C z a b) (i : Fin n) (e : Fin (n+n)) :
    C.safe (price C W n a b) (tree (Spine.motor (K:=K) W hn hr ha h l).code.program)
      (.prod ((Pending.store C n (n+n) (outer n) (inner n)).repr z) (.prod (.nat i.val) (.nat e.val))) :=
  Pending.step L (outer_pos _) (inner_pos _) hz.joint hz.output hz.active
    (by unfold price; dsimp only; omega)
    ((middle C W hn).mono (by unfold price; dsimp only; omega))
    ((smallA C W hn).mono (by unfold price; dsimp only; omega))
    ((smallB C W hn).mono (by unfold price; dsimp only; omega))
    ((fullB C W hn).mono (by unfold price; dsimp only; omega)) i e

end WLMI.ThreadBits.SpineChecks
end
