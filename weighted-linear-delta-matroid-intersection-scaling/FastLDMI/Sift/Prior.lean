import FastLDMI.Sift.Light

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


def start (v : Axis V) (w : Axis W) (G : Finset V) (ζ : Option (Event V K)) (Z : Matrix V W K) :=
  Pulse.cases ζ (fun _ => ref Z) fun o => do
    let h ← ref o.hub
    let l ← collect v G
    let f ← Shear.delta v false o
    Shear.sparse w l h f Z

theorem start_ok (v : Axis V) (w : Axis W) (u : Praised G ζ) (Z : Matrix V W K) :
    (start v w G ζ Z).valᵀ = Zᵀ * prior ζ ∧
    (start v w G ζ Z).time ≤ 110*(v.len+1)+20*G.card*w.len := by
  cases ζ with
  | none =>
    change Zᵀ = Zᵀ * (1 : Matrix V V K) ∧ 4 ≤ _
    rw [Matrix.mul_one]; exact ⟨rfl,by omega⟩
  | some o =>
    change Shear.Legal G o at u
    simp only [start,Pulse.cases,bind_val,bind_time,ref_time,ref_val,Shear.delta_val,prior]
    constructor
    · rw [← Shear.map_false u.on]
      exact Shear.sparse_correct v w u false Z
    have z := Shear.sparse_limit v w u false Z
    unfold Small.Code.listing at z
    have a : (Armed.ink o.scope o.row).card ≤ G.card :=
      card_le_card ((filter_subset ..).trans u.scope)
    have r := Nat.mul_le_mul_left (20*w.len) a
    have c := card_le_univ G
    rw [← v.length_eq] at c
    linarith only [z,r,c,collect_le v G,Shear.delta_time v false o]


end
end FastLDMI.Sift
