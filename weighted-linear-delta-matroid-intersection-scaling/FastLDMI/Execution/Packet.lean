import FastLDMI.Execution.Reenter

/-! # Payloads passed to the batch procedure

A trial appears in a ticket as an opaque, pass-through payload. The
table, aperture, indices, masks and colors are unchanged by the storage
convention for trial pointers. All traversals needed to produce the
tickets are part of the sheet procedure. -/

namespace FastLDMI.Blocking.Tree.Front
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Arms Arms.Dag Finset Control Numeric Numeric.Power
open MM (Result)
open MM.Schur (Sq)
noncomputable section

variable {K : Type} {N k b t m quota acc : ℕ} {X : Group N K}
  {ll rr : List (Group N K)} {axis : Axis (Fin N)} {g : Fin N → Fin N}
  {B : Sq K N} {S P : Finset (Fin N)} {u v i j : Fin N}
  {s : Stack N K} {f : Forecast N K}

variable {d : Curve.Sizes}

def payload (u : PacketInput d K) : PacketInput d K :=
  { u with claims := u.claims.map ticket }

@[simp] theorem payload_payload (u : PacketInput d K) : payload (payload u) = u := by
  simp [payload,List.map_map,Function.comp_def]

theorem claim (r : Authority d.capacity K) (u : PacketInput d K) :
    ticket r ∈ (payload u).claims ↔ r ∈ u.claims := by
  exact List.mem_map_of_injective (Function.LeftInverse.injective ticket_ticket)

def activate (y : Chest d K) (f : Forecast d.capacity K) :=
  let w := sheet f y.terms
  let z := ids d.capacity y.cursor f.finish.date
  let u : PacketInput d K :=
    ⟨f.finish.table.table,sheetLens w.value.1,w.value.2,z.value,available w.value.1,
      y.terms,y.diagonal.active,y.diagonal.colors,y.diagonal.cache,y.diagonal.pages⟩
  Result.mk (w.value.1,u) (fields 5+fields 2+fields 3+callWith 2+w.cost+arith1+
    callWith 3+z.cost+fields 2+fields 4+fields 2+produce 10+produce 2)

theorem activate_exact (y : Chest d K) (f : Forecast d.capacity K) :
    activate (chest y) (forecast f) =
      let w := Tree.prepare y f
      ⟨(w.value.1,payload w.value.2),w.cost⟩ := by
  simp only [activate,sheet_exact]
  rfl

theorem request_from (r : Authority d.capacity K) (y : Chest d K)
    (f : Forecast d.capacity K) :
    ticket r ∈ (activate (chest y) (forecast f)).value.2.claims ↔
      r ∈ (Tree.prepare y f).value.2.claims := by
  rw [activate_exact]
  exact claim _ _

end
end FastLDMI.Blocking.Tree.Front
