import FastLDMI.Audit.Sites.Align
import FastLDMI.Audit.Sites.Zone
import FastLDMI.Blocking.Pipe.Tree.Inspect

/-!
On retrieval the compact solve indexes the normal only at coordinates
in the selected region. This includes the kernel calculation and the
returned direction, with equality of both the data and timing fields.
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

theorem fire_local (v : ∀ i ∈ Y, p i = q i) (θ : MM.Seed) (B : Sq K N) :
    Needle.fire θ B p (compact (flags Y).value).value.index =
      Needle.fire θ B q (compact (flags Y).value).value.index := by
  let y := (compact (flags Y).value).value.index
  have a : p ∘ y = q ∘ y := by
    funext i
    apply v
    have h := Needle.selected_mem (MM.Schur.compact_chosen (flags Y).value) i
    rw [flags_value] at h
    exact h
  have e : Needle.load B y p = Needle.load B y q := by
    rw [Needle.load_eq,Needle.load_eq,Needle.test,Needle.test,a]
  change Needle.fire θ B p y = Needle.fire θ B q y
  simp only [Needle.fire,e]

theorem patch_local (v : AgreeRows A.rows A.normal q) (θ : MM.Kernels)
    (B : Sq K N) (U : Finset (Fin N)) :
    Patch.direct θ B A.site U = Patch.direct θ B (A.withRow q).site U := by
  have e : ∀ i ∈ (Archive.meet A.rows.toFinset U).value, A.normal i = q i := by
    rw [Archive.meet_eq]
    exact fun i h => v i (List.mem_toFinset.mp (mem_inter.mp h).1)
  simp only [Patch.direct,Label.site,Label.withRow,fire_local e θ.wide B]

theorem adjust_charge (s : Latch (Fin N)) (B : Sq K N) (p q : Fin N → K) (y : Fin k → Fin N) :
    (Stretch.adjust s B p y).cost = (Stretch.adjust s B q y).cost := by
  simp only [Stretch.adjust,MM.tabulate_uniform,Needle.response_eq]

theorem normals_local (v : ∀ i ∈ Y, p i = q i) (s : Latch (Fin N)) (B : Sq K N) :
    (Stretch.normals s B Y p).cost = (Stretch.normals s B Y q).cost ∧
      ∀ i ∈ s.trim Y, (Stretch.normals s B Y p).value i = (Stretch.normals s B Y q).value i := by
  constructor
  · simp only [Stretch.normals,adjust_charge s B p q]
  intro i x
  rw [Stretch.normals_value,Stretch.normals_value,Latch.normal,Latch.normal,
    v i (s.trim_sub x)]
  refine congrArg (_ + ·) (sum_congr rfl ?_)
  intro j y
  rw [v j (s.links_sub y)]

theorem bearing_local (v : ∀ i ∈ Y, p i = q i) (s : Latch (Fin N))
    (θ : MM.Kernels) (B : Sq K N) :
    Stretch.bearing s θ B Y p = Stretch.bearing s θ B Y q := by
  obtain ⟨a,h⟩ := normals_local v s B
  have t : ∀ i ∈ (s.clip Y).value.1,
      (Stretch.normals s B Y p).value i = (Stretch.normals s B Y q).value i := by
    rw [Latch.clip_value]
    exact h
  simp only [Stretch.bearing,a,fire_local t]

end

end FastLDMI.Audit.Sites
