import FastLDMI.Sift.Peak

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


abbrev Piece (V K : Type) := Finset V × Event V K × Option (Event V K)

def issue (v : Axis V) (C : Finset V) (h : V) (x : Store V K) (g : Grove.Code.Result V K) := do
  let d ← ref g.climb
  let b ← Grove.Code.labels v x.m x d 1
  let G ← Small.Code.sub v C b h
  let o ← get v G h g.store
  let t ← Grove.Code.mergers v x d
  let s ← read t h
  let u ← get v G h x
  let p ← test s (fun _ => ref none) (fun _ => ref (some u))
  let q ← Pulse.join o p
  Pulse.join G q

def deliver (C : Finset V) (h : V) (x : Store V K) (g : Grove.Code.Result V K) : Piece V K :=
  let G := base C x g.climb h
  (G,peak G h g.store,priorEvent C h x g.climb)

theorem issue_val (v : Axis V) (C : Finset V) (h : V) (x : Store V K) (g : Grove.Code.Result V K) :
    (issue v C h x g).val = deliver C h x g := by
  have l : (Grove.Code.labels v x.m x g.climb 1).val = rename x g.climb := rfl
  simp only [issue,bind_val,ref_val,l,Small.Code.sub_val,get_val,Pulse.read,test_val,
    Grove.Code.mergers_val,Pulse.join,deliver,priorEvent,base]

theorem issue_le (v : Axis V) (C : Finset V) (h : V) (x : Store V K) (g : Grove.Code.Result V K) :
    (issue v C h x g).time ≤ 340*(v.len+1) := by
  have l (d : Decision V K) : (Grove.Code.labels v x.m x d 1).time ≤ 16+128*(v.len+1) :=
    (block (le_refl 4) fun _ => block (le_refl 4) fun _ =>
      block (le_refl 4) fun _ => eval_le ..).trans (by omega)
  exact (block (ref_time _).le fun _ => block (l _) fun _ =>
    block (Small.Code.sub_le ..) fun _ => block (get_le ..) fun _ =>
    block (Grove.Code.mergers_le ..) fun _ => block (le_refl 3) fun _ =>
    block (get_le ..) fun _ => block (Grove.Code.branch _ (n:=1) le_rfl le_rfl) fun _ =>
    block (le_refl 4) fun _ => le_refl 4).trans (by omega)


end
end FastLDMI.Sift
