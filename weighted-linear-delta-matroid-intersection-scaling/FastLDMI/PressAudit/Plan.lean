import FastLDMI.PressAudit.Source
import FastLDMI.Weir.Series
import FastLDMI.Brook.Bind
import FastLDMI.Lagoon.Case

/-! Concrete source producers and pointer forwarding. -/

namespace FastLDMI.PressAudit
open LDMI Steps
open scoped Matrix

noncomputable section
variable {V U W H K A B : Type}

open Arms Global.Finder Crag
variable {n a : ℕ}

/-- The three source producers and their combining instruction.
This tree is the closure data already used by `Weir.compile`. -/
inductive Plan (H K : Type) where
  | nil
  | short {n : ℕ} (o : TJ.Extended.Reply H K) (l : List (Fin n))
  | long {n a : ℕ} (p : H) (z : List (TF.Entry H K)) (o : TJ.Many.Extended.Reply H K)
      (l : List (Basin.Event a n H K))
  | join (b : Bool) (x y : Plan H K)

/-- Select one pointer. Both children have already returned full results.
In particular there is no recursive chain of readers on the selected row. -/
def merge (b : Bool) (x y : List K × Cells K) := do
  let v ← Pulse.fst x
  let u ← Pulse.fst y
  let a ← Weir.plus v u
  let t ← Pulse.test b (fun _ => Pulse.snd x) (fun _ => Pulse.snd y)
  Pulse.join a t

variable [Field K]

/-- The only nonempty array used for a delayed source here is the
materialized `Cove.dock` row. That procedure ends with `Quay.longer`,
which is a `Pulse.tab`. -/
def Plan.run (g : H → K) : Plan H K → Count (List K × Cells K)
  | .nil => charge (Pulse.join [] (empty K))
  | .short (n := n) o l => do
      let r ← charge (Brook.values n o g)
      let z ← charge (Crag.listed l (Pulse.read r))
      charge (Pulse.join z (empty K))
  | .long (n := n) (a := a) p z o l => do
      let r ← charge (Cove.dock a p z g)
      let t ← charge (Quay.values n o g)
      let u ← charge (Cay.Code.sampleAll (Quay.row a) (Basin.gap a) r g t l)
      charge (Pulse.join u (⟨a+2,r⟩ : Cells K))
  | .join b x y => do
      let _ ← charge (Pulse.ref x)
      let _ ← charge (Pulse.ref y)
      let r ← x.run g
      let s ← y.run g
      charge (merge b r s)

def Represents (x : Plan H K) (T : Folio V H K) :=
  ∀ g, denotes series (x.run g) = charge (T.fast g)

def Available (T : Folio V H K) := ∃ p, Represents p T

theorem nil_represents :
    Represents (.nil : Plan H K) (Weir.initial V H K).val := by
  intro g
  apply (denotes_iff ..).mpr
  exact ⟨Prod.ext rfl wide_empty,rfl⟩

theorem short_run (o : TJ.Extended.Reply H K) (l : List (Fin n)) (g : H → K) :
    denotes series ((Plan.short o l).run g) = charge (Brook.readOut o l g) := by
  rw [Plan.run,Brook.readOut]
  apply denotes_then
  intro r
  apply denotes_then
  intro u
  exact (denotes_iff ..).mpr ⟨Prod.ext rfl wide_empty,rfl⟩

theorem long_run (p : H) (z : List (TF.Entry H K)) (o : TJ.Many.Extended.Reply H K)
    (l : List (Basin.Event a n H K)) (g : H → K) :
    denotes series ((Plan.long p z o l).run g) = charge (Lagoon.values p z o l g) := by
  rw [Plan.run,Lagoon.values]
  apply denotes_then
  intro r
  apply denotes_then
  intro t
  apply denotes_then
  intro u
  rfl

theorem merge_ok (b : Bool) (x y : List K × Cells K) :
    denotes series (charge (merge b x y)) =
    charge (do
      let v ← Pulse.fst (series x)
      let u ← Pulse.fst (series y)
      let a ← Weir.plus v u
      let w ← Pulse.test b (fun _ => Pulse.snd (series x)) (fun _ => Pulse.snd (series y))
      Pulse.join a w) := by
  cases b <;> rfl

theorem join_run {x y : Plan H K} {T W : Folio V H K} (h : Represents x T)
    (k : Represents y W) (b : Bool) (g : H → K) :
    denotes series ((Plan.join b x y).run g) = charge (Weir.quick b T W g) := by
  rw [Plan.run,Weir.quick]
  change denotes series (charge (Pulse.ref x) >>= fun _ =>
    charge (Pulse.ref y) >>= fun _ => x.run g >>= fun r => y.run g >>= fun s =>
    charge (merge b r s)) = _
  apply denotes_bind (g := fun _ => T.fast) (q := Pulse.ref T.fast) rfl
  intro _
  apply denotes_bind (g := fun _ => W.fast) (q := Pulse.ref W.fast) rfl
  intro _
  apply denotes_bind (h g)
  intro r
  apply denotes_bind (k g)
  exact merge_ok b r

end
end FastLDMI.PressAudit
