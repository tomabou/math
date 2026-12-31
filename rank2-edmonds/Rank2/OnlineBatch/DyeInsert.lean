import Rank2.OnlineBatch.Prefix

/-! The failed-visit branch adds a label to the set of exhausted
vertices. We read the old sparse set once, and charge this pass to its
bitmap conversion at the start of the visit. -/
set_option autoImplicit false
namespace Rank2.Online
open Large

namespace EF'
variable {A B : Wire} {J I α : Type} {p : Flow A B α} {v : J → α} {c a : ℕ}

@[macro_inline] def attach (e : EF' p v c a) (i : I) :
    EF' p (fun z : J × I => v z.1) c (a+1) where
  run h x := let q := e.run h x; ⟨((q.val.1,i),q.val.2),q.work+16,q.peak⟩
  ok := by
    intro K _ _ N h x y hx
    obtain ⟨z,w,ht,hr,hc⟩ := e.ok h hx
    exact ⟨z,w,ht,hr,hc.charge (show 16 ≤ 16384 by decide)⟩
  same := fun h r x =>
    ⟨congrArg (fun t => ((t.1,i),t.2)) (e.same h r x).1,
      congrArg (·+16) (e.same h r x).2⟩

end EF'

end Rank2.Online
