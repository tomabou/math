import FastLDMI.Tier.Install.Run

/-! # Every record remains strictly below the last exposed partition -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Install
open Polar Arbor Pulse Rewrite Traverse Sectional MM MM.Schur
noncomputable section
variable {V I K : Type} [DecidableEq V] [Fintype V] [Field K]
  {m n k : ℕ} {r : Axis V} {e : V ≃ Fin m} {i j h : V}
  {M B J L : Matrix V V K} {P : Book V K} {U : Store V K}
  {x : Traverse.State V K} {D : Finset V} {T : Finset (Fin m)} {θ : V → V}
  {F : Stream.Jobs V K k} {v : Reform.Archive K k m} {α : Fin k}
  {Y : Bin V K} {b : Bed V K} {c : V → Twig V K}

variable {P₀ : Book V K} {O : Polar.Change V K} {l t : ℤ}
  {policy : Policy} {z : Route.Locus policy F} {X : Stream.Square K m k}
  {a b₀ : ℕ} {R : Rect K k m} {u u₀ : Store V K}
  {j₀ : ℕ} {d : j₀ ≤ k} {y : Traverse.State V K} {w : Traverse.Entry V K}
  {s : V → K}


open Inventory Batch

variable [DecidableEq K] {G : Batch.Deck V K}

theorem compatible (r : Axis V) (v : Ready n G Y) :
    Compatible G (renew r G).val.1 := by
  intro i j s
  by_cases p : G.group i ∈ G.roots
  · obtain ⟨P,M,l,f,B,u,w,t⟩ := v.valid _ p
    obtain ⟨e,y,_⟩ := gather_frame (x:=G) (P₁:=mute P) r p t w
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => id)
    rw [(Inventory.active r p).owner (show G.part (G.group i) i from rfl),
      rollup_val,putPackets_owner r (show G.part (G.group i) i from rfl) y] at s
    cases Option.some.inj s
    exact (v.next _ p).symm
  rw [((v.old _).trans (passive r p)).owner (show G.part (G.group i) i from rfl)] at s
  exact v.consistent _ _ s

theorem indexed (a : Choice x D θ) (r : Axis V)
    (v : Traverse.Valid policy x n b₀) (g : Rewrite.Large x policy.threshold)
    (B : Matrix V V K) (i j : V) (h : (bin r x θ B).owner i = some j) :
    x.m i = x.m j := compatible r (inventory v a g B) i j h

omit [DecidableEq K] in
theorem split_step (a : Route.Step policy x w y) :
    ∃ i j, y.m i = w.item.hub ∧ y.m j = w.item.hub ∧ x.m i ≠ x.m j := by
  cases a with
  | @openAt _ _ _ _ _ z v =>
    obtain ⟨_,_,_,_,_,b,_⟩ := v.old
    obtain ⟨i,f,h⟩ := b.split
    refine ⟨i,z.origin,f,b.center,?_⟩
    rw [new_m f,new_m b.center]
    exact h


end
end FastLDMI.Tier.Install
