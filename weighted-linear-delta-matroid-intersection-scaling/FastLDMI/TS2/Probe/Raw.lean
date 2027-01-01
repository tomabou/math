import FastLDMI.TS2.Physical.State
import FastLDMI.TS2.Local.Run

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global Global.Finder Global.Badge
noncomputable section
namespace Probe

open Physical Compress
open Pulse (ref read put tab roll bind_val bind_time ref_val ref_time tab_val tab_le roll_le roll_val
  test test_val test_time fill fill_val fill_time cell cell_val cell_time vector vector_time vector_val
  invoke invoke_val invoke_time)
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {P : Input V K} {L M : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C D : V → Prop} {h i j : V} {φ : V → K} {l : ℤ} {mode : Bool}
    {a n m E : ℕ} {d : Fin a → V} {e : Fin n → V}
    {X : Info V K} {p : Place a n m} {z : State a K}
    {s : Slots (Fin n)} {B : Clock.Surface n K} {Y : Matrix (Fin n) (Fin m) K}
    {u : Fin m → Clock.Row a K} {r : Clock.Row a K}
    {o : Local.Desk K}

def source (d : Fin a → V) (x : Bed V K) (h : V) (φ : V → K) :=
  exactRow x.q h φ ∘ d

def calls (p : Place a n m) (d : Fin a → V) (x : Bed V K) (u : Fin m) :=
  fun i => tight x.q x.B (d i) (d (p.mark (p.rim u)))

def raw (p : Place a n m) (d : Fin a → V) (x : Bed V K) (h : V) (φ : V → K) :=
  source d x h φ :: List.ofFn (calls p d x)

def start (d : Fin a → V) (x : Bed V K) (h : V) (φ : V → K) :=
  tab (Strip.fin a) fun i => do
    let u ← read d i
    let w ← read x.q h
    let q ← read x.q u
    let b ← Pulse.intEq w q
    test b (fun _ => read φ u) (fun _ => ref 0)

theorem start_ok (d : Fin a → V) (x : Bed V K) (h : V) (φ : V → K) :
    (start d x h φ).Ensures (· = source d x h φ) (4+a*25) := by
  constructor
  · ext i
    simp only [start,source,tab_val,bind_val,Pulse.read,Pulse.intEq,test_val,ref_val,
      Function.comp_apply,exactRow,decide_eq_true_eq]
  refine (tab_le _ (n:=21) ?_).trans (by rw [Strip.fin_len])
  intro i
  simp only [bind_time,bind_val,Pulse.read,Pulse.intEq,test_time,ref_time]
  split <;> omega

def query (p : Place a n m) (d : Fin a → V) (x : Bed V K) (u : Fin m) :=
  tab (Strip.fin a) fun i => do
    let j ← read p.rim u
    let v ← read p.mark j
    let c ← read d v
    let r ← read d i
    let t ← read x.q r
    let z ← read x.q c
    let k ← Pulse.intNeg t
    let b ← Pulse.intEq k z
    test b (fun _ => cell x.B r c) (fun _ => ref 0)

theorem query_ok (p : Place a n m) (d : Fin a → V) (x : Bed V K) (u : Fin m) :
    (query p d x u).Ensures (· = calls p d x u) (4+a*44) := by
  constructor
  · ext i
    simp only [query,calls,tight,lead_apply,Pi.neg_apply,tab_val,bind_val,Pulse.read,
      Pulse.intEq,Pulse.intNeg,test_val,ref_val,cell_val,decide_eq_true_eq]
  refine (tab_le _ (n:=40) ?_).trans (by rw [Strip.fin_len])
  intro i
  simp only [bind_time,bind_val,Pulse.read,Pulse.intEq,Pulse.intNeg,test_time,cell_time,ref_time]
  split <;> omega

end Probe

end
end FastLDMI.TS2
