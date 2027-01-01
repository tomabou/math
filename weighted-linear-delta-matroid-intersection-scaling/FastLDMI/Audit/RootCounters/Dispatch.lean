import FastLDMI.Audit.RootCounters.Grid
import FastLDMI.Audit.RootCounters.Labels
import FastLDMI.Global.Concrete.Search

/-!
Insert the recorded counter loops at all three use sites: row
classification and the two matrix products of a root repair.
All other subcalls and their charges are inherited unchanged.
-/

open Matrix Finset LDMI Sum
namespace FastLDMI.RootCounters
open Global Global.Finder Polar Bundle Arms Arbor Platter Platter.Concrete
open Pulse Redo MM.Schur

noncomputable section
set_option synthInstance.maxSize 2400
set_option maxRecDepth 3500
set_option maxHeartbeats 550000

variable {V K : Type} [DecidableEq V] [Field K] [DecidableEq K]
    {b n : ℕ}

def update (d : Settings V K) (π : V ≃ Fin d.axis.len) (e : Fin b → V)
    (price : V → ℤ) (z : Spoke.Cell V K) (A : Matrix V V K) (B : Sq K b) := do
  let a ← original d.axis (slots b) e price z
  let t ← (do
    let r ← ref d.q
    let s ← ref r.wide
    let G ← invoke (generalized s a)
    grid d.menu d.N B G)
  let C ← pack π e A
  let F ← flip (slots b) (slots b) t
  let H ← grid d.menu d.N C F
  let Z ← restore d.axis π H
  scatter d.axis (slots b) e A Z

theorem update_eq (d : Settings V K) (π : V ≃ Fin d.axis.len) (e : Fin b → V)
    (price : V → ℤ) (z : Spoke.Cell V K) (A : Matrix V V K) (B : Sq K b) :
    update d π e price z A B =
      Platter.Concrete.repair d.axis π d.q d.menu d.N e price z A B := by
  simp only [update,Platter.Concrete.repair,Platter.Concrete.matrix,Platter.multiply,grid_eq]

def applyRow (d : Settings V K) (π : V ≃ Fin d.axis.len) (mate : V → V)
    (X : Store V K) (z : V → Spoke.Cell V K) (H : Finset V) (h : V) (y : State V K) := do
  let b ← bit H h
  let i ← Pulse.read mate h
  let u ← equal d.axis i h
  let skip ← either b u
  test skip (fun _ => ref y) fun _ => do
    let m ← ref X.m
    let l ← Platter.collect d.axis m h
    Pulse.inspect l (fun _ => ref y) fun j t => do
      let l := j::t
      let e ← vector l
      let idx ← Slate.index d.axis (slots l.length) e ⟨0,Nat.succ_pos _⟩
      let p ← Platter.Concrete.issue d mate X e idx h
      let z₀ ← Pulse.read z h
      let q ← ref X.q
      let A ← ref y.table
      let B ← ref p.vector
      let C ← update d π e q z₀ A B
      commit y e idx h p C

theorem applyRow_eq (d : Settings V K) (π : V ≃ Fin d.axis.len) (mate : V → V)
    (X : Store V K) (z : V → Spoke.Cell V K) (H : Finset V) :
    applyRow d π mate X z H = Platter.Concrete.step d π mate X z H := by
  funext h y
  simp only [applyRow,Platter.Concrete.step,Platter.Concrete.attempt,Platter.Concrete.start,
    Platter.Concrete.service,update_eq]

def build (d : Settings V K) (mate : V → V) (X : Store V K)
    (A : Matrix V V K) (z : V → Spoke.Cell V K) (g : ℕ) := do
  let m ← ref X.m
  let C ← Pulse.mask d.axis fun _ => ref true
  let l ← Slate.children d.axis C m
  let H ← flags d g m
  let i ← OrderTape.arrays d.axis d.axis.indices (.refl _)
  let y ← seed d.axis m A z
  let u ← Pulse.roll l ref y (applyRow d i mate X z H)
  showView m C H u

theorem build_eq (d : Settings V K) (mate : V → V) (X : Store V K)
    (A : Matrix V V K) (z : V → Spoke.Cell V K) (g : ℕ) :
    build d mate X A z g = Platter.Concrete.form d mate X A z g := by
  simp only [build,Platter.Concrete.form,Platter.Concrete.cycle,applyRow_eq,flags_eq]

variable {T I : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
    {h : Compressed.Catalog}

def lookup (d : Settings (Axes T I) K) (tt : Axis T) (ii : Axis I)
    (u : Functional h) (n : ℕ) (x : In T I K) := do
  let X ← fst x
  let p ← snd x
  let A ← fst p
  let l ← snd p
  let z ← fst l
  let l' ← snd l
  let live ← fst l'
  let l₀ ← snd l'
  let g ← fst l₀
  let m ← tab d.axis opposite
  let v ← build d m X A z g
  let b ← Platter.Concrete.query tt ii d.axis u n v live g
  report b

theorem lookup_eq (d : Settings (Axes T I) K) (tt : Axis T) (ii : Axis I)
    (u : Functional h) (n : ℕ) :
    lookup d tt ii u n = Platter.Concrete.search d tt ii u n := by
  funext x
  simp only [lookup,Platter.Concrete.search,build_eq]

end
end FastLDMI.RootCounters
