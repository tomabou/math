import FastLDMI.Global.Sprint.Cycle

/-! # The upper motion task on runtime arrays only -/

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Global.Sprint
open Numeric Distance Arbor Tier Polar Gliding Gliding.Canopy
noncomputable section
variable {T W I V K : Type} [Field K] [Fintype T] [Fintype I] [Fintype V]
  [DecidableEq T] [DecidableEq W] [DecidableEq I] [DecidableEq V]
  {B : Numeric.Tree T W} {P : Finset W} {S : Chart T I K}
  {U U' : Store (Axes T I) K} {D : MatrixD (Axes T I) W}
  {A G L : Square T I K} {x y : Store V K} {p : Motion.Decision V K}
  {m N n d j : ℕ} {k : ℤ} {R : V → Prop}
  {X Y H C : Matrix V V K} {M : Polar.Change V K} {Q : Arbor.Input V K}
  {a : Axis W} {v : Axis V} {ε γ : ℝ} {β : MM.Bank}

open Pulse

abbrev Input (T I K W : Type) :=
  Scene T I K W × Square T I K × (W → ℕ)

abbrev Output (T I K W : Type) := Moved T I K W × Square T I K

def combine (p : Pulse (Pair (Axes T I) K)) (q : Pulse (SiteGrid T I W)) := do
  let z ← p
  let U ← Pulse.fst z
  let G ← Pulse.snd z
  let D ← q
  let w ← Pulse.join U D
  Pulse.join w G

theorem combine_val (p : Pulse (Pair (Axes T I) K)) (q : Pulse (SiteGrid T I W)) :
    (combine p q).val = ((p.val.1,q.val),p.val.2) := rfl

theorem combine_cost (p : Pulse (Pair (Axes T I) K)) (q : Pulse (SiteGrid T I W)) :
    (combine p q).time = 17+p.time+q.time := by
  simp only [combine,bind_time,Pulse.fst,Pulse.snd,Pulse.join]
  omega

variable [DecidableEq K]

def execute (t : Axis T) (a : Axis W) (v : Axis (Axes T I)) (i : T)
    (β : MM.Bank) (s : Input T I K W) : Pulse (Output T I K W) := do
  let f ← Pulse.fst s
  let p ← Pulse.snd s
  let G ← Pulse.fst p
  let δ ← Pulse.snd p
  let B ← ref f.tree
  let g ← ref f.grid
  let x ← ref f.live
  let q ← ref x.snap
  let U ← ref q.tree
  let y ← ref x.active
  let P ← ref f.chosen
  let r ← ref B.pos
  let w ← Pulse.join y P
  let u ← Pulse.join r w
  let j ← Pulse.join U u
  let z ← Pulse.join j G
  combine (run t a v β z) (Sweep.doubled a v B i δ g)

def hardware (t : Axis T) (a : Axis W) (v : Axis (Axes T I)) (i : T)
    (β : MM.Bank) : HighMove T I K W :=
  ⟨fun s z n => z = (execute t a v i β s).val ∧ n = (execute t a v i β s).time⟩

theorem deterministic (t : Axis T) (a : Axis W) (v : Axis (Axes T I)) (i : T)
    (β : MM.Bank) : (hardware (K:=K) t a v i β).task.Deterministic := by
  intro x y z j k p q
  exact ⟨p.1.trans q.1.symm,p.2.trans q.2.symm⟩

variable {y₀ : Face T I K} {δ : W → ℕ} {α : I → ℤ}

def request (B : Numeric.Tree T W) (D : SiteGrid T I W) (U : Store (Axes T I) K)
    (G : Square T I K) (y : Face T I K) (α : I → ℤ) (P : Finset W) (δ : W → ℕ) :
    Input T I K W :=
  (Global.scene B D (Panel.display y (Panel.ordinary y U)) α P,G,δ)

theorem execute_val (t : Axis T) (a : Axis W) (v : Axis (Axes T I)) (i : T)
    (β : MM.Bank) :
    let p := run t a v β (work B U G y₀.chart.live P)
    let q := Sweep.doubled a v B i δ D
    (execute t a v i β (request B D U G y₀ α P δ)).val = ((p.val.1,q.val),p.val.2) := by
  simp only [execute,bind_val,ref_val,Pulse.fst,Pulse.snd,Pulse.join,
    combine_val,request,Global.scene,Panel.display,Panel.ordinary,work]

theorem execute_time (t : Axis T) (a : Axis W) (v : Axis (Axes T I)) (i : T)
    (β : MM.Bank) :
    let p := run t a v β (work B U G y₀.chart.live P)
    let q := Sweep.doubled a v B i δ D
    (execute t a v i β (request B D U G y₀ α P δ)).time = 65+p.time+q.time := by
  simp only [execute,bind_time,bind_val,ref_time,ref_val,Pulse.fst,Pulse.snd,Pulse.join,
    combine_cost,request,Global.scene,Panel.display,Panel.ordinary,work]
  omega

end
end FastLDMI.Global.Sprint
