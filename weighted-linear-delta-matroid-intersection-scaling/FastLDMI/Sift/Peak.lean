import FastLDMI.Sift.Pick

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Sift
open Polar Arbor Unroll Isle
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P Q : Input V K} {D C E : Finset V} {A B L N : Matrix V V K} {i j h : V}
  {n k t a z m M p u : ℕ} {s : Fin k → Event V K} {o : Event V K}
  {w : Path P D s} {x y : Store V K} {f : V → K} {b : Bed V K}
  {r : V → Twig V K} {l : ℤ} {τ : Twig V K} {q : V → ℤ}
open Crossing Stash
open Small Motion Stability Tower
open scoped Classical
variable {G : Finset V} {d : Decision V K} {α : ℤ} {μ : V → V}
variable {g : Grove.Code.Result V K} {o' : Event V K} {ζ : Option (Event V K)}
variable {W : Type} [Fintype W] [DecidableEq W] {R : Matrix W V K}
variable [DecidableEq K]
open Crest Pulse
variable {v : Axis V} {w' : Axis W} {Z : Matrix V W K} {ρ : List (Event V K)}


def event (v : Axis V) (G : Finset V) (h : V) (l : ℤ) (f : V → K) (b : Bed V K) := do
  let r ← Thaw.someCells v G (Pulse.read f)
  let u ← ref h
  let s ← ref G
  let k ← ref l
  let a ← ref b
  ref (Event.mk s u r k a)

theorem event_val (v : Axis V) (G : Finset V) (h : V) (l : ℤ) (f : V → K) (b : Bed V K) :
    (event v G h l f b).val = stamp G h l f b := by
  have e : (Thaw.someCells v G (Pulse.read f)).val = fun i => if i ∈ G then f i else 0 :=
    funext fun i => Thaw.someCells_val ..
  rw [event,bind_val,e]
  rfl

theorem event_le (v : Axis V) (G : Finset V) (h : V) (l : ℤ) (f : V → K) (b : Bed V K) :
    (event v G h l f b).time ≤ 14*(v.len+1) := by
  have c := card_le_univ G
  rw [← v.length_eq] at c
  exact (block (Thaw.someCells_le v G (n:=3) (f:=Pulse.read f) (fun _ => le_rfl)) fun _ =>
    le_refl 9).trans (by omega)

def get (v : Axis V) (G : Finset V) (h : V) (x : Store V K) := do
  let z ← tab v fun _ => ref (0:K)
  let t ← read x.nodes h
  Grove.Code.inspectTwig t
    (fun _ => event v G h 0 z x.toBed)
    (fun _ _ => event v G h 0 z x.toBed)
    (fun l f b _ => event v G h l f b)

theorem get_val (v : Axis V) (G : Finset V) (h : V) (x : Store V K) :
    (get v G h x).val = peak G h x := by
  simp only [get,bind_val,tab_val,ref_val,Pulse.read,Grove.Code.twig_val,peak]
  cases x.nodes h <;> exact event_val ..

theorem get_le (v : Axis V) (G : Finset V) (h : V) (x : Store V K) :
    (get v G h x).time ≤ 41*(v.len+1) := by
  exact (block (tab_le _ (n:=1) (fun _ => le_rfl)) fun _ =>
    block (le_refl 3) fun _ => Grove.Code.twig_le _ (event_le ..)
    (fun _ _ => event_le ..) (fun _ _ _ _ => event_le ..)).trans (by omega)


end
end FastLDMI.Sift
