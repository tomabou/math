import FastLDMI.Global.Concrete.Form

/-! # Calling the ordinary routine with determinism as the only requirement -/

open Matrix Finset LDMI LDMI.Check Sum
open scoped Matrix symmDiff
namespace FastLDMI.Platter.Concrete
open Global Global.Finder Polar Bundle Arms Arbor Scaling Small Pulse Redo
noncomputable section
set_option synthInstance.maxSize 2300
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
    {b n : ℕ} {ε : ℝ}
open MM.Schur

open Blocking.Tree

/-- This proof is needed to interpret a call, on every syntactic argument. -/
def Functional (p : Compressed.Catalog) : Prop :=
  ∀ {T I K : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
    [Field K] [DecidableEq K] (tt : Axis T) (ll : Axis (Axes T I)) n s H,
    Task.Deterministic (p.task (K:=K) tt ll n s H)

variable {T I : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
    {C : ℝ} {h : Compressed.Catalog}

theorem functional (u : Compressed.Uniform h C ε) : Functional h := @u.det

theorem routine_det (tt : Axis T) (ii : Axis I) (ll : Axis (Axes T I))
    (u : Functional h) (n : ℕ) (s : Slots (Axes T I)) (H : Finset (Axes T I)) :
    (routine (K:=K) tt ii ll h n s H).Deterministic := by
  unfold routine
  apply Batch.det
  · exact u tt ll n s H
  exact deterministic (extract ll)

def query (tt : Axis T) (ii : Axis I) (ll : Axis (Axes T I)) (u : Functional h)
    (n : ℕ) (view : View (Axes T I) K) (live : Finset T) (g : ℕ) := do
  let H ← fst view
  let x ← snd view
  let s ← fst x
  let y ← snd x
  let B ← fst y
  let z ← snd y
  let goal ← Pulse.join live g
  let r ← Pulse.join z goal
  let w ← Pulse.join B r
  let arg ← Pulse.join s w
  Pulse.call (routine (K:=K) tt ii ll h n s H)
    (routine_det (K:=K) tt ii ll u n s H) arg (∅,∅,0)

def search (d : Settings (Axes T I) K) (tt : Axis T) (ii : Axis I)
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
  let v ← form d m X A z g
  let b ← query tt ii d.axis u n v live g
  report b

theorem search_eq (d : Plan ε (Axes T I) K) (tt : Axis T) (ii : Axis I)
    (u : Compressed.Uniform h C ε) (n : ℕ) :
    search (erase d) tt ii (functional u) n = Platter.search d tt ii u n := rfl

end
end FastLDMI.Platter.Concrete
