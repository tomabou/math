import FastLDMI.Blocking.Pipe.Tier.LiteTender

/-! The promised interface is implemented by the synchronized numeric routine, with exactly its existing allocation and demand charges. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite
open Finset LDMI Micro Arms.Dag Spool
open MM (Result)
open Control
noncomputable section
open Flow
variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    [Fintype I] [Fintype X] {A : I → I → K} {d : Arms.Dag.Order X}
    {w : Zone I X K} {rq : Room w.plan.slot} {q : Room d}
    {C E : Finset I} {D : Type}
namespace Hardware

open Station
variable {L H T : Finset I} {hs : List (Finset I)} {μ : List X}
    {s : Domain I}
variable {cap : ℕ} {ln : Memo.Link X I K}

namespace Backend

open Numeric
variable {N n : ℕ} {V Y : Type}
    {supplier : Service N V Y K}
    {a₀ : Layout (Fin N) q} {o₀ : Arms.Dag.Order (Fin N)}

def numeric (a : Layout (Fin N) q) (o : Arms.Dag.Order (Fin N)) (D : Type)
    (p : Service N V Y K) : Backend (Fin N) K D :=
  ⟨Port.numeric a o D p,Numeric.prepare K N⟩

theorem numeric_ok (h : supplier.Valid n) (a : Layout (Fin N) q)
    (o : Arms.Dag.Order (Fin N)) (D : Type) :
    (numeric a o D supplier).Valid a o supplier.value := by
  intro r y _ m
  change file a o (supplier.supply r y).value r.columns m =
    file a o supplier.value r.columns m
  apply file_only
  intro i f
  rw [h.ready,install_value,if_pos f]

theorem exact_invoice (h : supplier.Valid n) (l : Ledger (Fin N) D) :
    (numeric a₀ o₀ D supplier).invoice l = Numeric.execution supplier l := by
  simp only [invoice,pack,numeric,Port.charges h]
  rfl

theorem exact_rounds (h : supplier.Valid n) (u : Decision (Fin N) D) :
    Numeric.walk (numeric a₀ o₀ D supplier).invoice u.record = Numeric.rounds supplier u := by
  have id : (numeric a₀ o₀ D supplier).invoice = Numeric.execution supplier :=
    funext (exact_invoice h)
  rw [id]
  rfl

end Backend


end Hardware

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

