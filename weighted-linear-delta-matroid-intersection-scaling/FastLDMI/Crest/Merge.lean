import FastLDMI.Crest.Node

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Crest
open Polar Arbor Unroll Isle
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P Q : Input V K} {D C E : Finset V} {A B L N : Matrix V V K} {i j h : V}
  {n k t a z m M p u v : ℕ} {s : Fin k → Event V K} {o : Event V K}
  {w : Path P D s} {x y : Store V K} {f : V → K} {b : Bed V K}
  {r : V → Twig V K} {l : ℤ} {τ : Twig V K} {q : V → ℤ}
open Crossing Stash
open Small Motion Stability Tower
open scoped Classical
variable {G : Finset V} {d : Decision V K} {α : ℤ} {μ : V → V}
variable {g : Grove.Code.Result V K} {o' : Event V K} {ζ : Option (Event V K)}
variable {W : Type} [Fintype W] [DecidableEq W] {R : Matrix W V K}
variable [DecidableEq K]
local notation "wing" => (Stash.base C x d h)
local notation "mid" => (Grove.layer C P.mate x d 1)
local notation "next₀" => (Grove.next C P.mate x d 1)
local notation "out" => (Grove.clean C P.mate x d 1)
local notation "root₀" => (peak wing h out)
local notation "prev₀" => (peak wing h x)


def priorEvent (C : Finset V) (h : V) (x : Store V K) (d : Decision V K) :=
  if Many x d h then none else some (peak (base C x d h) h x)
variable (z₀ : Scene P C x L) (w₀ : Hunt.Action x.m x.B x.q α f C d)
  (k₀ : Huge M a C x d h)
include z₀ w₀ k₀

theorem step1 (m : Many x d h) :
    Impact C x out root₀ none := by
  have v := add z₀ w₀ k₀ m
  have e := prune v
  rw [Grove.clean,peak_at e]
  apply Impact.fresh rfl
  intro i t
  change i ∈ wing at t
  have p : (out).m i = h := (label z₀ w₀ k₀ _).mpr (mem_part.mp t).2
  change Stash.stack C out i = _ :: _
  rw [Stash.stack,p,part_eq z₀ w₀ k₀]
  change (out).nodes h = _ at e
  rw [e,visit]
  have l : part wing x.m (x.m i) = part C x.m (x.m i) := by
    have y := Shade.narrowing (w:=rename x d) (m:=x.m) (i:=i)
      (fun _ g => Armed.coarser (z₀.change w₀) g) C
    rw [(mem_part.mp t).2] at y
    exact y
  rw [l]
  rfl

theorem step2 (m : ¬ Many x d h) (s : 2 ≤ M) :
    Impact C x out root₀ (some prev₀) := by
  obtain ⟨l,k,b,r,j⟩ := solo z₀ w₀ k₀ m s
  have a₀ := old z₀ w₀ k₀ m j
  have v := modify z₀ w₀ k₀ m j
  have e := prune v
  have y := live z₀ w₀ k₀ v
  refine .extend _ a₀.1 (a₀.2.1.trans y.2.1.symm) ?_ ?_
  · change (out).nodes h = _ at e
    rw [peak_at e,peak_at j]; rfl
  intro i p
  have u : (out).m i = h := (y.1.root p).trans y.2.2
  rw [y.2.1,← a₀.2.1] at p
  have q := (a₀.1.root p).trans a₀.2.2
  change (out).nodes h = _ at e
  rw [Stash.stack,Stash.stack,u,q,part_eq z₀ w₀ k₀,past z₀ w₀ k₀ m,e,j]
  rfl

theorem affect (s : 2 ≤ M) :
    Crown C out root₀ ∧ (root₀).scope = wing ∧ (root₀).hub = h ∧
      Impact C x out root₀ (priorEvent C h x d) := by
  rw [priorEvent]
  split
  next m =>
    have r := live z₀ w₀ k₀ (add z₀ w₀ k₀ m)
    exact ⟨r.1,r.2.1,r.2.2,step1 z₀ w₀ k₀ m⟩
  next m =>
    obtain ⟨_,_,_,_,g⟩ := solo z₀ w₀ k₀ m s
    have r := live z₀ w₀ k₀ (modify z₀ w₀ k₀ m g)
    exact ⟨r.1,r.2.1,r.2.2,step2 z₀ w₀ k₀ m s⟩


end
end FastLDMI.Crest
