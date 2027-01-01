import FastLDMI.GuardRows.Tree
import FastLDMI.Window.Ship.Move
import FastLDMI.Window.Tiles.Attach

/-! Substitute the sparse constructor at both forest installation sites. -/

namespace FastLDMI.GuardRows
open LDMI Gliding Finset Steps
open MM (Result)
open scoped Matrix

noncomputable section
variable {V U K : Type}

open Arbor
variable [Fintype V] [DecidableEq V] [Field K]

def attach (v : Axis V) (C : Finset V) (p : Ship.Packet V K) (z : Store V K)
    (old : ForestMemory v K) : Result (Store V K) :=
  if h : 0 < p.box.n then
    let y := forest v C (Tiles.small p) old
    let r := Tiles.weld v p.box.ax h p.box.out p.box.into C z y.value p.answer.2.2
    ⟨r.value,y.cost+r.cost+60⟩
  else ⟨z,5⟩

theorem attach_eq (v : Axis V) (C : Finset V) (p : Ship.Packet V K) (z : Store V K)
    (old : ForestMemory v K) : attach v C p z old = Tiles.attachTo v C p z := by
  simp only [attach,forest_eq]
  rfl

variable {T I W : Type} [DecidableEq T] [DecidableEq W] [DecidableEq K]

def launch (v : Axis V) (β : MM.Bank) (B : Numeric.Tree T W) (w : W)
    (e : V → Axes T I) (g : Axes T I → V) (x : Store (Axes T I) K)
    (t : Finset T) (u : ℤ) (old : ForestMemory v K) : Result (Epoch.Output V K) :=
  let y := install v (Recode.view e g x) old
  let s := Ship.tickets v e B w t
  let p := Cells.vector v (g ∘ mate ∘ e)
  let r := Cells.vector v (fun _ => (none : Option V))
  let a := Stations.elements v
  let b := Ship.warm v p.value s.value y.value u
  let z := Epoch.travel v β p.value r.value a.val s.value 0 u b.value
  ⟨z.value,y.cost+s.cost+p.cost+r.cost+a.time+b.cost+z.cost+96⟩

theorem launch_eq (v : Axis V) (β : MM.Bank) (B : Numeric.Tree T W) (w : W)
    (e : V → Axes T I) (g : Axes T I → V) (x : Store (Axes T I) K)
    (t : Finset T) (u : ℤ) (old : ForestMemory v K) :
    launch v β B w e g x t u old = Ship.launch v β B w e g x t u := by
  simp only [launch,install_eq]
  rfl

end
end FastLDMI.GuardRows
