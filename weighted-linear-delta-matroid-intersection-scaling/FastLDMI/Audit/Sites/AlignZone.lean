import FastLDMI.Audit.Sites.Fire

/-!
The charged patch and alignment operations on an installed descriptor
are unchanged by stale contents outside its retained list. In particular
the pass over all addresses in `adjust` need not assume that unwritten
cells are zero.
-/

open Matrix Finset LDMI
namespace FastLDMI.Audit.Sites
open Arms Arms.Dag Arms.Coordinates

variable {V K : Type} [DecidableEq V] [Field K] {d : Axis V}
    {s u : Finset V} {h : V → V} {B : Matrix V V K} {f : V → K}
    {n k j m : ℕ}

open FastLDMI.Blocking FastLDMI.Blocking.Tree FastLDMI.Blocking.Tree.Front
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open Numeric Numeric.Power Control
open MM.Schur (Sq mask compact)
open Tree.Tier
noncomputable section
variable [DecidableEq K] {N b c t : ℕ} {axis : Axis (Fin N)} {g : Fin N → Fin N}
  {B : Sq K N} {U Y : Finset (Fin N)} {A : Label (Fin N) K}
  {p q : Fin N → K} {s : Latch (Fin N)} {θ : MM.Kernels}

def changeRow (x : Header N K) (q : Fin N → K) : Header N K :=
  ⟨⟨{x.data.site with normal := q},x.data.rows⟩,x.mask,x.engine,x.first⟩

theorem installed_patch {x : Header N K} (a : x.Valid axis)
    (e : AgreeRows x.data.rows x.data.site.normal q) (θ : MM.Kernels) (B : Sq K N)
    (U : Finset (Fin N)) :
    Patch.direct θ B x.view.site U = Patch.direct θ B (changeRow x q).view.site U := by
  let A : Label (Fin N) K := ⟨x.data.rows,x.data.site.pivot,x.data.site.normal⟩
  have p : x.data.rows.toFinset = x.mask := by rw [a,order_set];rfl
  have r := patch_local (A:=A) e θ B U
  dsimp only [A,Label.site,Label.withRow] at r
  rw [p] at r
  exact r

theorem installed_align {x : Header N K} (a : x.Valid axis)
    (e : AgreeRows x.data.rows x.data.site.normal q)
    (s : Latch (Fin N)) (g : Fin N → Fin N) (θ : MM.Kernels) (B : Sq K N)
    (U : Finset (Fin N)) (pkt : Physical.Packet K N) (R : List (Fin N)) (n : ℕ) :
    alignRows s g θ B x U pkt R n ↔ alignRows s g θ B (changeRow x q) U pkt R n := by
  have p : ∀ i ∈ (Archive.meet x.mask U).value, x.data.site.normal i = q i := by
    rw [Archive.meet_eq]
    intro i b
    apply e i
    rw [a]
    exact mem_order.mpr (mem_inter.mp b).1
  simp only [alignRows,changeRow,bearing_local p]

end

end FastLDMI.Audit.Sites
