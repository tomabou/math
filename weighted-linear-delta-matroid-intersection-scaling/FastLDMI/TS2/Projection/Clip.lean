import FastLDMI.TS2.Projection.Position

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Arms Global.Finder
noncomputable section
namespace Projection

open Compress Port
variable {V U K : Type} [DecidableEq V] [DecidableEq U] [Field K] [Fintype V] [Fintype U]
    {s : Slots V} {t : Slots U} {g : U → U} {e : U → V} {π : V → U}
    {B β : Matrix V V K} {A : Matrix U U K} {f y x : V → K} {r : U → K}
    {D R J : Finset V} {d b : Finset U} {w : V → ℕ} {p i j h : V} {k l : U}

variable {u : Record U K}

open Pulse (ref read put tab roll bind_val bind_time ref_val ref_time tab_val tab_le roll_le roll_val
  fill fill_val fill_time cell cell_val cell_time)
variable {a : Axis U} {v : Axis V}

def pull {X : Type} (a : Axis U) (e : U → V) (x : V → X) :=
  tab a fun i => do
    let j ← read e i
    read x j

theorem pull_val {X : Type} (a : Axis U) (e : U → V) (x : V → X) :
    (pull a e x).val = x ∘ e := rfl

theorem pull_time {X : Type} (a : Axis U) (e : U → V) (x : V → X) :
    (pull a e x).time ≤ 4+a.len*11 := tab_le _ (n:=7) fun _ => le_rfl

def clip (a : Axis U) (e : U → V) (B : Matrix V V K) :=
  fill a a fun i j => do
    let k ← read e i
    let l ← read e j
    cell B k l

theorem clip_val (a : Axis U) (e : U → V) (B : Matrix V V K) :
    (clip a e B).val = B.submatrix e e := rfl

theorem clip_time (a : Axis U) (e : U → V) (B : Matrix V V K) :
    (clip a e B).time ≤ 6+a.len*(8+a.len*19) := fill_time _ _ (n:=15) fun _ _ => le_rfl

def localize (a : Axis U) (e : U → V) (π : V → U) (s : Slots V) :=
  tab a fun i => do
    let j ← read e i
    let h ← read s.hub j
    read π h

theorem localize_val (a : Axis U) (e : U → V) (π : V → U) (s : Slots V) :
    (localize a e π s).val = project s e π := rfl

theorem localize_time (a : Axis U) (e : U → V) (π : V → U) (s : Slots V) :
    (localize a e π s).time ≤ 4+a.len*15 := tab_le _ (n:=11) fun _ => le_rfl

abbrev Panel (U K : Type) := (U → U) × Matrix U U K × (U → K) × (U → ℕ)

def input (a : Axis U) (e : U → V) (π : V → U) (s : Slots V) (B : Matrix V V K)
    (f : V → K) (w : V → ℕ) := do
  let g ← localize a e π s
  let A ← clip a e B
  let t ← pull a e f
  let l ← pull a e w
  let x ← Pulse.join t l
  let y ← Pulse.join A x
  Pulse.join g y

theorem input_val (a : Axis U) (e : U → V) (π : V → U) (s : Slots V) (B : Matrix V V K)
    (f : V → K) (w : V → ℕ) :
    (input a e π s B f w).val = (project s e π,B.submatrix e e,f ∘ e,w ∘ e) := rfl

theorem input_time (a : Axis U) (e : U → V) (π : V → U) (s : Slots V) (B : Matrix V V K)
    (f : V → K) (w : V → ℕ) :
    (input a e π s B f w).time ≤ 36+a.len*(45+a.len*19) := by
  have b := localize_time a e π s
  have c := clip_time a e B
  have l := pull_time a e f
  have m := pull_time a e w
  simp only [input,bind_time,Pulse.join]
  linarith

end Projection

end
end FastLDMI.TS2
