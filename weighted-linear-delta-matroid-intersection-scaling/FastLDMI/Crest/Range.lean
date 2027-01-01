import FastLDMI.Crest.Action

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


def Fences (G : Finset V) (g : Grove.Code.Result V K) :=
  Borderless (inside G) g.climb.back ∧ Borderless (inside G) g.descend.back ∧
    Borderless (inside G) g.remove.back

theorem Fences.all (b : Fences G g) : Borderless (inside G) (motion g) :=
  (b.1.mul b.2.1).mul b.2.2

theorem Fences.masked (b : Fences G g) :
    mask G g.climb.back * mask G g.descend.back * mask G g.remove.back =
      mask G (motion g) := by
  rw [mask_mul b.2.1,mask_mul b.2.2,motion]

variable (z₀ : Scene P C x L) (w₀ : Hunt.Action x.m x.B x.q α f C d)
include z₀ w₀

theorem fences_of (v : ∀ i j, rename x d i = rename x d j → (i ∈ G ↔ j ∈ G)) :
    Fences G (Grove.Code.outcome C P.mate x d 1 f) := by
  have t := Grove.Unit.interim z₀ w₀
  have u := z₀.change w₀
  have p := Prune.coherent (Grove.Unit.after z₀ w₀).forest univ
  exact ⟨fun _ _ n => v _ _ (u.rename_iff.mpr (u.consistent.localBack n)),
    fun _ _ n => v _ _ (t.undo_ok.localBack n),
    fun _ _ n => v _ _ (Shade.source_eq t (p.localBack n))⟩

theorem fences : Fences C (Grove.Code.outcome C P.mate x d 1 f) :=
  fences_of z₀ w₀ (Stage.group z₀ w₀)

theorem other : Fences (C \ wing) (Grove.Code.outcome C P.mate x d 1 f) := by
  apply fences_of z₀ w₀
  intro i j t
  have y : i ∈ C ↔ j ∈ C := Stage.group z₀ w₀ _ _ t
  simp only [mem_sdiff,Stash.base,mem_part,y,t]

theorem wing_part : Fences wing (Grove.Code.outcome C P.mate x d 1 f) := by
  apply fences_of z₀ w₀
  intro i j t
  have y : i ∈ C ↔ j ∈ C := Stage.group z₀ w₀ _ _ t
  simp only [Stash.base,mem_part,y,t]


end
end FastLDMI.Crest
