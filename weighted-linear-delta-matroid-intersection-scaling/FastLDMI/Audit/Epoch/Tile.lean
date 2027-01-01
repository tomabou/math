import FastLDMI.Audit.Epoch.Network

/-! A physical diagonal read takes the tile factors alone. The guarded
program has no fallback to a nonlocal matrix entry, even off the live mask. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.EpochAudit
open Finset LDMI Micro Arms.Dag Spool Control Lite Lite.Station
noncomputable section

variable {I X K D P Q R J : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    [Fintype I] [Fintype X] {w : Zone I X K} {C E F G L : Finset I} {A : I → I → K}
    {p : Driver I P Q R} {s : R} {g : P → R} {e : Pulse I Q} {k : Controller w p}
    {v : Tower I Q J} {τ : Tower I P R} {μ : List X} {hs : List (Finset I)}
    {n m t W cap fuel batch lim : ℕ} {xs : List P} {recpt : Receipt I K D Q}

open MM (Result)
variable {r : LocalData I K} {H T : Finset I} {width depth height : ℕ}

def point (r : LocalData I K) (H : Finset I) (x i : I) : Result K :=
  if x ∈ H ∧ i ∈ H then
    let q := dotRead x i (r.base x i) (r.terms x)
    ⟨q.value,2+1+1+3+(1+4+4+1+2+1+4+q.cost+1)+1⟩
  else ⟨0,2+1+1+1+1⟩

def sweep (r : LocalData I K) (H : Finset I) (x : I) : List I → Result (I → K)
  | [] => ⟨0,1+1+1⟩
  | i::is =>
    let t := sweep r H x is
    let s := point r H x i
    ⟨Function.update t.value i s.value,1+1+1+4+t.cost+4+s.cost+1+1⟩

def tile (r : LocalData I K) (ax : Axis I) (H : Finset I) (x : I) :=
  let t := sweep r H x ax.indices
  Result.mk t.value (1+1+1+4+t.cost)

def Local (r : LocalData I K) (w : Zone I X K) :=
  ∀ x, tile r w.dia w.H x = w.backend.gather w.dia w.H x

omit [DecidableEq K] [Fintype I] [Fintype X] in
theorem Local.granted (z : Local r w) (s : Finset I) :
    Local r (w.granted s) := z

omit [DecidableEq K] [Fintype I] [Fintype X] in
theorem Local.of_cell (e : ∀ x i, point r w.H x i = w.backend.cell w.H x i) :
    Local r w := by
  intro x
  have h : ∀ l, sweep r w.H x l = w.backend.scan w.H x l := by
    intro l
    induction l with
    | nil => rfl
    | cons _ _ ih => simp only [sweep,Backend.scan,e,ih]
  simp only [tile,Backend.gather,h]

omit [DecidableEq K] [Fintype I] [Fintype X] in
theorem Local.base (h : w.H = ∅) (r : LocalData I K) : Local r w := by
  apply of_cell
  intro x i;simp [point,Backend.cell,h]

omit [Fintype X] in
theorem Local.band (p : 0 < width) (v : accurate w.matrix T width height r)
    (h : w.backend = .delayed (hotTile p v))
    (e : w.H ∈ Bank.rows T width depth) : Local r w := by
  apply of_cell
  intro x i;rw [h,local_only p v e];rfl

theorem agree {u v : MM.Result P} (a : u.value = v.value) (b : u.cost = v.cost) : u = v := by
  cases u;cases v;congr

omit [Fintype X] in
theorem tile_exec (h : Local r w) (x : I) :
    tile r w.dia w.H x = (Read.diag w).run x := by
  rw [h x]
  exact agree (Backend.gather_value ..) rfl

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.EpochAudit
