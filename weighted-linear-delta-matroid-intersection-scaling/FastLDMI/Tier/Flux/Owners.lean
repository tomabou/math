import FastLDMI.Tier.Flux.Support

/-! # The visible mask is exactly the unoccupied part of the directory -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Flux
open Polar Arbor Pulse Rewrite Install Traverse Sectional MM MM.Schur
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

theorem covered (r : Axis V) (o : Ready n G Y) (p : G.group i ∈ G.roots) :
    (renew r G).val.1.owner i = some (G.next (G.group i)) := by
  obtain ⟨P,M,l,f,B,u,w,t⟩ := o.valid _ p
  obtain ⟨e,y,_⟩ := gather_frame (x:=G) (P₁:=mute P) r p t w
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => id)
  rw [(Inventory.active r p).owner (show G.part (G.group i) i from rfl),
    rollup_val,putPackets_owner r (show G.part (G.group i) i from rfl) y]

theorem owner (r : Axis V) (B : Matrix V V K) (s : Choice (z.stage 0) D θ) (i : V) :
    (bin r (z.stage 0) θ B).owner i = none ↔
      ¬folded ((z.stage 0).nodes ((z.stage 0).m i)) := by
  obtain ⟨_,_,v⟩ := z.valid 0
  have p := inventory v s (large z.bottom) B
  have u := z.fixed 0 i
  constructor
  · intro h w
    have b := covered (i:=i) r p ((mem_frontier ..).mpr ⟨u,w⟩)
    nomatch h.symm.trans b
  intro h
  exact free r _ θ B h (v.local_empty (i:=i) (by
    intro n
    obtain ⟨_,_,_,_,_,_,a⟩ := Traverse.mem_boundary.mp n
    exact h (by rw [a]; trivial))) i rfl


end
end FastLDMI.Tier.Flux
