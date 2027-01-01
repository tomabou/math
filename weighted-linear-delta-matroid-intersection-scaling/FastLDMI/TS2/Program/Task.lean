import FastLDMI.TS2.Program.Glide

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global Global.Finder Global.Badge
noncomputable section
namespace Program

open Physical
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {P : Input V K} {L M J : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C S : Finset V} {D : V → Prop} {h i j : V} {φ : V → K} {l : ℤ} {mode : Bool}
    {a n m r : ℕ} {d : Fin a → V} {e : Fin n → V} {γ : V → Fin a}
    {X Y : Info V K} {z y z₀ : State a K}

open Atlas
open Pulse (ref read put tab roll bind_val bind_time ref_val ref_time tab_val tab_le roll_le roll_val
  test test_val test_time)
variable [DecidableEq K]

variable {ρ : Fin n → Fin a} {k : Fin a}

variable {E : ℕ} {o : Local.Desk K} {p : Physical.Place a n m}

open Small Isle Moves
variable {Q R : Queue a K}

open Pulse (fill fill_val fill_time cell cell_val cell_time mask mask_val mask_le)
open Compress
variable {t : Twig V K} {s : Store V K} {v : Axis V}
    {N T w : ℕ} {u : V ≃ Fin a}

open Output Planner
variable {b : Ambient.Layout V}

abbrev Request (V K : Type) (a : ℕ) :=
  (V → V) × V × Fin a × Twig V K × (Fin a → V)

/-- The paid command traversal needs the stored low matrices and
representatives. The ambient mate table need not be inspected. -/
def run (layout : Ambient.Layout V) (N : ℕ) (o : Local.Desk K) (r : Request V K a) := do
  let x ← Pulse.snd r
  let h ← Pulse.fst x
  let y ← Pulse.snd x
  let k ← Pulse.fst y
  let z ← Pulse.snd y
  let t ← Pulse.fst z
  let d ← Pulse.snd z
  weighted layout N o h k t d

theorem run_ok (layout : Ambient.Layout V) (p : 0 < N) (n : a ≤ Fintype.card V) (j : Fintype.card V ≤ N)
    (y : Rates.Budget o true N a E T) (r : Alt P.mat) (i : Honest P) (z : Real P D h q L t)
    (u : Span D d) (k : Fin a) :
    (run layout N o (P.mate,h,k,t,d)).Ensures (finish P D h q L d) (Rates.full N N a E T) := by
  have s := weighted_ok layout p (n.trans j) y r i z u k
  have b := cost_le (Fin.pos k) (by omega) y j
  simp only [run,Pulse.Ensures,bind_val,bind_time,Pulse.fst,Pulse.snd]
  exact ⟨s.1,by have := s.2; omega⟩

def task (layout : Ambient.Layout V) (a N : ℕ) (o : Local.Desk K) : Tied.Process V K a :=
  Recursive.exec (run layout N o)

theorem det (layout : Ambient.Layout V) (a N : ℕ) (o : Local.Desk K) :
    Scaling.Task.Deterministic (task layout a N o) := Recursive.unique _

theorem verified (layout : Ambient.Layout V) {f c : ℕ} (p : 0 < N) (n : a ≤ Fintype.card V) (j : Fintype.card V ≤ N)
    (y : Rates.Budget o true N a E T) (e : Rates.full N N a E T ≤ Tied.due N f c a) :
    Tied.Verified (task layout a N o) N f c := by
  refine ⟨det layout a N o,?_⟩
  intro P D h q L t d k r i z u w _
  obtain ⟨⟨X,b,g⟩,l⟩ := run_ok layout p n j y r i z u k
  exact ⟨X.read d,⟨_,⟨b.symm,rfl⟩,l.trans e⟩,rfl,g.correct u k w,
    (fun i => g.cheap u i (mem_univ i)),X,rfl,g⟩

end Program

end
end FastLDMI.TS2
