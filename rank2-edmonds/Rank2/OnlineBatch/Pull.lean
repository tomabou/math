import Rank2.Online.Fetch
import Rank2.OnlineBatch.FullCells

/-! Explicit cost for loading a captured label. The input and output
wire stores of a closure need not themselves contain the label map. -/
set_option autoImplicit false
namespace Rank2.Online
open Large
variable {A B : Wire} {I J T α β : Type} [Fintype I]
  {v : J → α} {g : T → β} {a c : ℕ}

@[macro_inline] def EC.pull {p : α → Code A B} (d : Slots I J) (i : I)
    (e : ∀ j, EC (p (v j)) c a) :
    EC (p (Slots.view v d i)) c (limit (Fintype.card I)+a+1) :=
  EC.fetch (fun _ => d.val.read i) rfl (d.val.prepaid i d.property)
    (d.val.read_cost i).2 (fun j h => by rw [Slots.view,← h]; exact e j)

@[macro_inline] def EF'.pull {p : α → Flow A B β} (d : Slots I J) (i : I)
    (e : ∀ j, EF' (p (v j)) g c a) :
    EF' (p (Slots.view v d i)) g c (limit (Fintype.card I)+a+1) :=
  EF'.fetch (fun _ => d.val.read i) rfl (d.val.prepaid i d.property)
    (d.val.read_cost i).2 (fun j h => by rw [Slots.view,← h]; exact e j)

@[macro_inline] def EF'.pullEq {p : Flow A B β} (d : Slots I J) (i : I)
    (e : ∀ j, v j=Slots.view v d i → EF' p g c a) :
    EF' p g c (limit (Fintype.card I)+a+1) :=
  EF'.fetch (fun _ => d.val.read i) rfl (d.val.prepaid i d.property)
    (d.val.read_cost i).2 (fun j h => e j (congrArg v h))

end Rank2.Online
