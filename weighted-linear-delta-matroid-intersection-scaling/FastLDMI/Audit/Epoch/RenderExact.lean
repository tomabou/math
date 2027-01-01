import FastLDMI.Audit.Epoch.Render

/-! Both projections, including time, are preserved. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.EpochAudit
open Finset LDMI Micro Arms.Dag Spool Control Lite Lite.Station
noncomputable section

variable {I X K D P Q R J : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    [Fintype I] [Fintype X] {w : Zone I X K} {C E F G L : Finset I} {A : I → I → K}
    {p : Driver I P Q R} {s : R} {g : P → R} {e : Pulse I Q} {k : Controller w p}
    {v : Tower I Q J} {τ : Tower I P R} {μ : List X} {hs : List (Finset I)}
    {n m t W cap fuel batch lim : ℕ} {xs : List P} {recpt : Receipt I K D Q}

open MM (Result)
variable {r : LocalData I K} {M : I → I → K} {f : P → Q}

omit [Fintype X] in
theorem render_exact (v : Local r w) (h : Aligned w M) (c : Program w n f) (x : P) :
    render r M c x = c.run x := by
  induction c with
  | micro => rfl
  | access => simp only [render,access_eq h];rfl
  | make | expose => rfl
  | diagonal => exact tile_exec v _
  | closure => simp only [render,collect_value];rfl
  | pair _ _ l u | seq _ _ l u | bind _ _ l u =>
    rw [render]
    simp only [l,u];rfl
  | cap _ _ ih => exact ih _
  | @branch _ _ _ _ _ p _ _ _ _ _ i j k =>
    rw [render]
    simp only [i,j,k,Program.run,Program.time]
    cases p x <;> rfl
  | @opt _ _ _ _ _ _ p _ _ _ _ _ i j k =>
    rw [render]
    simp only [i,j,k,Program.run,Program.time]
    cases p x <;> rfl
  | @cases _ _ _ _ _ _ _ p _ _ _ _ _ i j k =>
    rw [render]
    simp only [i,j,k,Program.run,Program.time]
    cases p x <;> rfl

def poll (r : LocalData I K) (M : I → I → K) {P Q R : Type} {p : Driver I P Q R} (k : Controller w p) (s : R) :
    MM.Result (Scalar.Output I Q R) :=
  match k with
  | .regular c _ => render r M c.look s
  | .credit =>
    let v := render r M (inspectCode (w.granted s.1.1)) s
    ⟨v.value,1+1+1+v.cost⟩

def load (r : LocalData I K) (M : I → I → K) {P Q R : Type} {p : Driver I P Q R} (k : Controller w p) (s : R) (x : P) :
    MM.Result R :=
  match k with
  | .regular c _ => render r M c.read (s,x)
  | .credit => render r M (acquireCode w) (s,x)

theorem poll_eq (v : Local r w) (h : ∀ i ∈ C, M i = w.matrix i)
    (u : Permit C E k s) : poll r M k s = k.look s := by
  cases k with
  | regular c e => exact render_exact v (fun i hi => h i (u hi)) _ _
  | credit =>
    have a : Aligned (w.granted s.1.1) M := fun i hi => h i (u.1 hi)
    simp only [poll,Controller.look,render_exact (v.granted _) a]

theorem load_eq (v : Local r w) (h : w.stock = ∅) (k : Controller w p) (s : R) (x : P) :
    load r M k s x = k.read s x := by
  have a : Aligned w M := by simp [Aligned,h]
  cases k <;> exact render_exact v a _ _

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.EpochAudit
