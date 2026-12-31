import Rank2.UniformForest.Enumerate
import Rank2.UniformForest.Saved

/-! Install a dense directory of vertex sets for the concrete headers.
A single pass through the ambient range suffices for all the filters. -/
set_option autoImplicit false
namespace Rank2.UniformForest
open UniformDense (Post Same tick pass fill fillW fill_ok)
variable {α β : Type} {n m p q k t w b u : ℕ}

open Forest
variable {Y : Memory m p}

open Slots

namespace Saved

/-- Read an owner tag, unpack the header and return the option. -/
def grouped (u : Saved m p) : Run (Book m m) :=
  pass (fill fun v => .step (u.owner v) 20) build

/-- Another dense directory, this time for the roots themselves.
One common bucket is sufficient. -/
def roots (u : Saved m p) : Run (Book m 1) :=
  pass (fill fun v => .step (if u.root v then some 0 else none) 28) build

def groupedW (m : ℕ) := fillW m 20 + 4 + buildW m m
def rootsW (m : ℕ) := fillW m 28 + 4 + buildW m 1

structure Grouped (u : Saved m p) (d : Book m m) : Prop where
  valid : d.Valid
  owner : ∀ v, d.owners.get v = u.owner v

structure Roots (u : Saved m p) (d : Book m 1) : Prop where
  valid : d.Valid
  root : ∀ v, d.owners.get v = some 0 ↔ u.root v = true

theorem grouped_ok (u : Saved m p) : Post u.grouped (groupedW m) 0 u.Grouped := by
  have hf := fill_ok (f:=fun v => Run.step (u.owner v) 20) (w:=20) (b:=0)
    (P:=fun v t => t=u.owner v) (fun _ => ⟨rfl,le_rfl,le_rfl⟩)
  refine hf.pass (f:=build) (w':=buildW m m) (b':=0) (fun t ht => ?_)
  exact ((build_ok t).imp (by rintro d ⟨h,hv⟩;exact ⟨hv,by rwa [h]⟩))

theorem roots_ok (u : Saved m p) : Post u.roots (rootsW m) 0 u.Roots := by
  let f := fun v => Run.step (if u.root v then some (0 : Fin 1) else none) 28
  have hf := fill_ok (f:=f) (w:=28) (b:=0)
    (P:=fun v t => t=some 0 ↔ u.root v = true) (fun v => ⟨by simp [f,Run.step],le_rfl,le_rfl⟩)
  refine hf.pass (f:=build) (w':=buildW m 1) (b':=0) (fun t ht => ?_)
  exact ((build_ok t).imp (by rintro d ⟨h,hv⟩;exact ⟨hv,by rwa [h]⟩))

theorem group_budget (m : ℕ) : groupedW m + rootsW m ≤ 400*(m+1) := by
  unfold groupedW rootsW buildW fillW
  omega

end Saved
end Rank2.UniformForest
