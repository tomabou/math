import FastLDMI.Tier.Rewrite.Origin

/-! # Functional meaning of one bottom-up replacement -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Rewrite
open Polar Arbor Sectional
noncomputable section
variable {V U I K : Type} [DecidableEq V] [Fintype V] [Field K]
  [DecidableEq U] [Fintype U] [DecidableEq I] [Fintype I]
  {C E : V → Prop} {a : U → V} {f : V → K} {l t : ℤ}
  {i j b : V} {h₀ h₁ h₂ : U} {u : Store V K} {x : Bed V K}
  {P Q P₀ : Book V K} {M N A : Polar.Change V K} {Y Z : Bin V K}
  {o o' p q w : V → ℤ} {L B J : Matrix V V K} {c : V → Twig V K} {y : Twig V K}
  {J₀ : Finset U} {D : Finset V}

variable {S : Selection V K}

open Traverse Replay MM MM.Schur
variable {m k j₀ : ℕ} {e : V ≃ Fin m} {r : Axis V}
  {F : Stream.Jobs V K k} {α : Fin k} {T : Finset (Fin m)}
  {X : Stream.Square K m k} {R : Rect K k m} {v : Reform.Archive K k m}
  {policy : Policy} {z : Route.Locus policy F} {d : j₀ ≤ k}


def value (z : Route.Locus policy F) (e : V ≃ Fin m) (T : Finset (Fin m))
    (v : Reform.Archive K k m) (t : ℕ) :=
  plan z e T v t ∘ e

def transport (z : Route.Locus policy F) (e : V ≃ Fin m) (T : Finset (Fin m))
    (v : Reform.Archive K k m) (t : ℕ) (d : t ≤ k) :=
  block e (Replay.stageMap z e T v t d)

def center (e : V ≃ Fin m) (v : Reform.Archive K k m) (α : Fin k) :=
  e.symm (v.plan.step α).hub

def row (e : V ≃ Fin m) (v : Reform.Archive K k m) (α : Fin k) :=
  (v.plan.step α).norm ∘ e

def boundary (e : V ≃ Fin m) (v : Reform.Archive K k m) (g : V → V) :=
  remainder g (v.log.contacts.submatrix e e)

def labels (e : V ≃ Fin m) (F : Stream.Jobs V K k)
    (v : Reform.Archive K k m) (α : Fin k) (u : Store V K) :=
  fun i => if i ∈ (F α).item.scope then center e v α else u.m i

def rates (e : V ≃ Fin m) (F : Stream.Jobs V K k)
    (v : Reform.Archive K k m) (α : Fin k) (u : Store V K) :=
  fun i => if i ∈ (F α).item.scope then
    grow u.q (center e v α) (F α).item.len i else u.q i

def node (e : V ≃ Fin m) (F : Stream.Jobs V K k)
    (v : Reform.Archive K k m) (α : Fin k) (u : Store V K) :=
  Twig.fork (F α).item.len (row e v α) u.toBed u.nodes

def splice (e : V ≃ Fin m) (F : Stream.Jobs V K k)
    (v : Reform.Archive K k m) (α : Fin k) (u : Store V K) : Store V K where
  m := labels e F v α u
  q := rates e F v α u
  B := boundary e v (labels e F v α u)
  nodes := Function.update u.nodes (center e v α) (node e F v α u)

def cell (x : Traverse.State V K) (i : V) := x.part (x.m i)

structure Marked (z : Route.Locus policy F) (e : V ≃ Fin m) (T : Finset (Fin m))
    (v : Reform.Archive K k m) (j : ℕ) (u : Store V K) : Prop where
  internal : ∀ i, (z.stage j).m (u.m i) = (z.stage j).m i
  same : ∀ i l, (z.stage j).m i = (z.stage j).m l → u.m i = u.m l
  price : u.q = value z e T v j
  outer : u.B = boundary e v u.m

structure Playback (z : Route.Locus policy F) (e : V ≃ Fin m) (T : Finset (Fin m))
    (v : Reform.Archive K k m) (j : ℕ) (d : j ≤ k)
    (S : Selection V K) (Y : Bin V K) (u : Store V K) : Prop
    extends Marked z e T v j u where
  restore : ∀ i P M, Fits S (cell (z.stage j) i) P →
    Stored P (z.stage j).bank (cell (z.stage j) i) ((z.stage j).m i)
      (z.stage j).q M ((z.stage j).nodes ((z.stage j).m i)) →
    Back S (cell (z.stage j) i) P (z.stage j).q Y (u.m i) u.q
      (convert (transport z e T v j d) M S.pick) (u.nodes (u.m i))

namespace Marked
variable (g : Marked z e T v j₀ u)
include g

theorem iff : u.m i = u.m j ↔ (z.stage j₀).m i = (z.stage j₀).m j := by
  refine ⟨fun y => ?_,g.same _ _⟩
  rw [←g.internal i,y,g.internal j]

theorem fixed (i : V) : u.m (u.m i) = u.m i := g.same _ _ (g.internal i)

end Marked

namespace Playback
variable (h : Playback z e T v j₀ d S Y u)
include h

theorem known (c : (z.stage j₀).m i = b) (p : Fits S ((z.stage j₀).part b) P)
    (a : Stored P (z.stage j₀).bank ((z.stage j₀).part b) b
      (z.stage j₀).q M ((z.stage j₀).nodes b)) :
    Back S ((z.stage j₀).part b) P (z.stage j₀).q Y (u.m i) u.q
      (convert (transport z e T v j₀ d) M S.pick) (u.nodes (u.m i)) := by
  subst b; exact h.restore i P M p a

end Playback

end
end FastLDMI.Tier.Rewrite
