import FastLDMI.Tower.Main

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

variable (z₀ : Scene P C x L) (w₀ : Hunt.Action x.m x.B x.q α f C d)
  (k₀ : Huge M a C x d h)
include z₀ w₀ k₀

theorem fixed : rename x d h = h := by
  obtain ⟨i,e⟩ := Stash.nonempty k₀
  have := (z₀.change w₀).fixed i
  rwa [(mem_part.mp e).2] at this

theorem in_group : h ∈ wing := by
  obtain ⟨i,e⟩ := Stash.nonempty k₀
  have a := (Armed.sane z₀ w₀).root _ (mem_part.mp e).1
  rw [(mem_part.mp e).2] at a
  exact Small.childAt a

theorem head (b : i ∈ wing) : d.group i = h := by
  have m := ((z₀.change w₀).root_region (fixed z₀ w₀ k₀) k₀.full).2
  exact (congrFun m i).mp (mem_part.mp b).2

theorem shut (b : i ∈ wing) : Arbor.below mid i = none :=
  full_closed (z₀.change w₀) _ _ (by rw [(mem_part.mp b).2]; exact k₀.full)

theorem label : ∀ i, (out).m i = h ↔ rename x d i = h := by
  intro i
  have u := shut z₀ w₀ k₀ (in_group z₀ w₀ k₀)
  constructor
  · intro g
    change scatter mid i = h at g
    have v := (Grove.Unit.interim z₀ w₀).same i
    rw [g] at v
    exact v.symm.trans (fixed z₀ w₀ k₀)
  intro e
  have v : (mid).m i = (mid).m h := e.trans (fixed z₀ w₀ k₀).symm
  change scatter mid i = h
  rw [scatter,Arbor.below_eq v,u]
  exact e

theorem part_eq : part C (out).m h = wing :=
  filter_congr fun i _ => label z₀ w₀ k₀ i

theorem unchanged : (next₀).nodes h = Grove.node C P.mate x d 1 h := by
  change recover mid h = _
  rw [recover,shut z₀ w₀ k₀ (in_group z₀ w₀ k₀)]
  rfl

theorem past (m : ¬ Many x d h) : part C x.m h = wing :=
  filter_congr (fun i _ => (congrFun ((z₀.change w₀).old_region (fixed z₀ w₀ k₀) (.inl m)).2 i).to_iff)


end
end FastLDMI.Crest
