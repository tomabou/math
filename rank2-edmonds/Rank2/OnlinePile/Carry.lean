import Rank2.OnlinePile.Cut
import Rank2.Forest.Proposal

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlinePile
open Online Online.Ordinal
open Forest Forest.Circuit OnlineAssets OnlinePack UniformForest.Travel
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}

variable {s u v t p r : ℕ} {E : Engine d m (Channel p)} {Z : Code A (Point d)}

open Circuit.Job
@[macro_inline] def under (B : Wire) {j : Work A m p} (v : Payload j c t) :
    Payload (pull (Code.fst (B:=B)) j) c (t+2) :=
  ⟨v.mask,v.correct,v.sites,v.once,v.listed,v.rules,v.valid,(EC.fst.seq v.point).up (by omega)⟩

@[macro_inline] def liftItem (B : Wire) (j : Item A m p c t) :
    Item (Both A B) m p c (t+2) :=
  ⟨Guard.wrap (pull (Code.fst (B:=B)) j.source.spec),
    by rw [Guard.spec_wrap];exact under B j.payload⟩

theorem lift_view (B : Wire) (j : Item A m p c t) :
    Item.view (liftItem B j) = pull (Code.fst (B:=B)) j.source.spec := Guard.spec_wrap _

@[macro_inline] def carry (B : Wire) (l : Jobs A m p c t) :
    Parcel (Jobs (Both A B) m p c (t+2)) :=
  ⟨l.map (liftItem B),32*(extent l).val+32⟩

theorem carry_ok (B : Wire) (l : Jobs A m p c t) :
    Jobs.view (carry B l).val = copy (Code.fst (B:=B)) (Jobs.view l) ∧
    (carry B l).work ≤ 32*volume (Jobs.view l)+32 := by
  constructor
  · unfold Jobs.view carry
    simp only [copy,List.map_map,Function.comp_def,lift_view]
    rfl
  · exact Nat.add_le_add_right (Nat.mul_le_mul_left _ ((extent_ok l).1.le.trans (lengths l))) _

end Rank2.OnlinePile

