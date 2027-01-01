import FastLDMI.Tier.Clip.Result
import FastLDMI.Tier.Surface.Proof

/-! # Installation reads exactly the priced fan plan and contact square -/

open Matrix Finset LDMI Sum
namespace FastLDMI.Tier
open Polar Arbor Traverse Inventory
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P Q : Book V K} {M N : Polar.Change V K} {Y Z : Bin V K}
  {u : Store V K} {D C : V → Prop} {v : Twig V K} {q : V → ℤ}
  {m n a b k : ℕ} {i j h : V} {l : ℤ} {f : V → K}
  {B : Bed V K} {c : V → Twig V K} {d : Disk V K}
  {x y : Traverse.State V K} {t : Policy} {w : Traverse.View V K}
  {r : Axis V} {s : Traverse.Entry V K} {α β : Fin k}
  {F : Stream.Jobs V K k} {z : Route.Locus t F}


open Rewrite
variable {θ mate : V → V} {T : Finset (Fin n)} {e : V ≃ Fin n}
  {A : Matrix V V K} {v₀ : Reform.Archive K k n} {j₀ : ℕ}
  {X : Stream.Square K n k} {W : MM.Schur.Rect K k n}

namespace Surface.Mirrors
variable {v₁ : Reform.Archive K k n} (g : Mirrors v₀ v₁)
include g

theorem incoming_eq (e : V ≃ Fin n) :
    incoming e v₀ = incoming e v₁ := by rw [incoming,incoming,g.2]

theorem splice_eq (e : V ≃ Fin n) (F : Stream.Jobs V K k) (α : Fin k)
    (u : Store V K) : splice e F v₀ α u = splice e F v₁ α u := by
  unfold splice labels rates node Rewrite.boundary center Rewrite.row
  rw [g.1,g.2]

theorem replay_eq (e : V ≃ Fin n) (F : Stream.Jobs V K k)
    (u : Store V K) (d : j₀ ≤ k) :
    replay e F v₀ u j₀ d = replay e F v₁ u j₀ d := by
  induction j₀ with
  | zero => rfl
  | succ j ih => rw [replay,replay,ih,g.splice_eq]

variable [DecidableEq K]

theorem launch_eq (r : Axis V) (mate : V → V) (x : Traverse.State V K)
    (e : V ≃ Fin n) (U : Finset V) (θ : V → V) :
    launch r mate x e v₀ U θ = launch r mate x e v₁ U θ := by
  simp only [launch,incoming,Rewrite.boundary,g.2]

theorem rebuild_eq (r : Axis V) (mate : V → V) (x : Traverse.State V K)
    (e : V ≃ Fin n) (F : Stream.Jobs V K k) (U : Finset V) (θ : V → V) :
    rebuild r mate x e F v₀ U θ = rebuild r mate x e F v₁ U θ := by
  rw [rebuild,rebuild,g.launch_eq,g.replay_eq]

end Surface.Mirrors

end
end FastLDMI.Tier
