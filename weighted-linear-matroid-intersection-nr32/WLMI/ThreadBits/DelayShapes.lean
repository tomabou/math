import WLMI.ThreadBits.DelayProducts

/-! # Checkpoint products at their actual padded dimensions -/
noncomputable section
namespace WLMI.ThreadBits.Product
open WLMI.History WLMI.Height WLMI.Gauss WLMI.ProductBits WLMI.MM
open WLMI.Twin (tree Link Value)
variable {K : Type} [Field K] [DecidableEq K] (C : Machine K)
    {a b c k l m n r s u t q h : ℕ}

set_option maxRecDepth 8192
set_option maxHeartbeats 900000

theorem On.mono {C : Machine K} {P : MM.Product K m n k t} (hp : On C P u q) (hh : q ≤ h) :
    On C P u h := fun A B hv => ⟨C.mono (hp A B hv).check hh,(hp A B hv).value⟩

variable (F : MM.Shapes) (hr : 0 < r) (hn : r ≤ n)

theorem middle :
    On C (smallMiddle F hr hn) u (fee C F.P.rule (scale r) u) := by
  apply representation C _ (Twin.Proofs.WLMI.MM.smallMiddle C.link F hr hn)
  intro X Y h
  exact of_scale C F.P ⟨by decide,by decide,by decide⟩ (scale_pos r)
    (scale_le r (by decide : 6 ≤ 10)) le_rfl (inner_le r) h

theorem saveL :
    On C (smallLeft F hr hn) u (fee C F.P.rule (scale r) u) := by
  apply representation C _ (Twin.Proofs.WLMI.MM.smallLeft C.link F hr hn)
  intro X Y h
  exact of_scale C F.P ⟨by decide,by decide,by decide⟩ (scale_pos r)
    (scale_lo r) le_rfl le_rfl h

theorem saveR :
    On C (smallRight F hr hn) u (fee C F.Q.rule (scale r) u) := by
  apply representation C _ (Twin.Proofs.WLMI.MM.smallRight C.link F hr hn)
  intro X Y h
  let p := F.Q.ofScale (K:=K) ⟨by decide,by decide,by decide⟩ (scale_pos r)
    (m:=outer r) (k:=outer r) le_rfl (scale_lo r) le_rfl
  let w := p.limit (ceiling hr le_rfl F.Q.multiplier 8)
  apply strip C hr hn (scale_le r (by decide : 6 ≤ 8)) (scale_le r (by decide : 6 ≤ 8))
    (outer_hi hr) (Nat.pow_pos (scale_pos _)) w _ h
  exact fun _ _ h' => of_scale C F.Q ⟨by decide,by decide,by decide⟩ (scale_pos r)
    le_rfl (scale_lo r) le_rfl h'

theorem flushR :
    On C (fullRight F hr hn) u (fee C F.B.rule (scale r) u) := by
  apply representation C _ (Twin.Proofs.WLMI.MM.fullRight C.link F hr hn)
  intro X Y h
  let p := F.B.ofScale (K:=K) ⟨by decide,by decide,by decide⟩ (scale_pos r)
    (k:=outer r) (scale_lo r) (scale_lo r) le_rfl
  let w := p.limit (ceiling hr le_rfl F.B.multiplier 11)
  apply strip C hr hn ((scale_lo r).trans (scale_le r (by decide : 10 ≤ 11)))
    (scale_le r (by decide : 6 ≤ 11)) (by omega) (Nat.pow_pos (scale_pos _)) w _ h
  exact fun _ _ h' => of_scale C F.B ⟨by decide,by decide,by decide⟩ (scale_pos r)
    (scale_lo r) (scale_lo r) le_rfl h'

end WLMI.ThreadBits.Product
end
