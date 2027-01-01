import FastLDMI.Audit.Epoch.Procedure

/-! Install the same compiled stack, including the supplied delayed
diagonal, then charge the synchronously recovered plan. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.EpochAudit
open Finset LDMI Micro Arms.Dag Spool Control Lite Lite.Station
noncomputable section

variable {I X K D P Q R J : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    [Fintype I] [Fintype X] {w : Zone I X K} {C E F G L : Finset I} {A : I → I → K}
    {p : Driver I P Q R} {s : R} {g : P → R} {e : Pulse I Q} {k : Controller w p}
    {v : Tower I Q J} {τ : Tower I P R} {μ : List X} {hs : List (Finset I)}
    {n m t W cap fuel batch lim : ℕ} {xs : List P} {recpt : Receipt I K D Q}


open Setup Numeric
open MM (Result)
variable {V B : Type} {N : ℕ}
    {U : Service N V B K} {A : Table N K}
    {S L : Finset (Fin N)} {φ : Fin N → Fin N}
    {o : Arms.Dag.Order (Fin N)} {h : DenseRow o}
    {width depth : ℕ} {mode : Bool} {back : Backend A} {bs : List (Bid D (Fin N) K)}
    {p : Output N D K} {r : Result (List (Table N K))}

def Launched (U : Service N V B K) (o : Arms.Dag.Order (Fin N)) (h : DenseRow o)
    (A : Table N K) (S L : Finset (Fin N)) (φ : Fin N → Fin N)
    (width depth cap batch lim : ℕ) (mode : Bool) (back : Backend A)
    (bs : List (Bid D (Fin N) K)) (p : Output N D K) (r : Result (List (Table N K))) :=
  let kit := Setup.compile o h A S L φ width depth cap mode
  let w := lagZone o A S L φ cap mode back
  kit.value = canonical o A S L φ width depth cap mode ∧
    kit.value.seeds = expectedLine w kit.value.names L kit.value.masks ∧
    ∃ q, ProcedureRun U w rfl kit.value.names kit.value.masks cap batch lim bs q r ∧ p = engage kit q

theorem Launched.erase
    (g : Launched U o h A S L φ width depth cap batch lim mode back bs p r) :
    Routed o h A S L φ width depth cap batch lim mode back bs p ∧ r = rounds U p.value.1 := by
  obtain ⟨k,s,q,f,rfl⟩ := g
  exact ⟨⟨k,s,q,f.erase.1,rfl⟩,f.erase.2⟩

theorem launch (ok : U.Valid n) (val : U.value = A)
    (g : Guide A S L) (v : Palette A S L φ)
    (size : Fintype.card (Fin N) ≤ width * depth)
    (space : 2 * Fintype.card (Fin N) + 2 * bs.length + depth ≤ cap) (e : 0 < lim)
    (z : Routed o h A S L φ width depth cap batch lim mode back bs p) :
    Launched U o h A S L φ width depth cap batch lim mode back bs p (rounds U p.value.1) := by
  obtain ⟨k,s,q,f,rfl⟩ := z
  refine ⟨k,s,q,?_,rfl⟩
  obtain ⟨out,y,_⟩ := Bank.period g v size space o
  have plan := Bank.program_valid (o:=o) (cap:=cap) g v size
  have l : 2*Fintype.card (Fin N)+2*bs.length+(Bank.rows (L \ S) width depth).length ≤ cap := by
    rw [Bank.rows_length];exact space
  have st := Bank.stamps (n:=Fintype.card (Fin N)) (cap:=cap) (n₀:=bs.length) (by omega)
  obtain ⟨ld,b,t⟩ := timed plan g v Bank.sockets st l y mode
  rw [k] at f
  rw [k]
  exact procedure_online (w:=lagZone o A S L φ cap mode back) ok val plan rfl e l y t f

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.EpochAudit
