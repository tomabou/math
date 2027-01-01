import FastLDMI.Tier.Clipped
import FastLDMI.Tier.Forced.Plan

/-! # Intrinsic edge normalization survives changes of the packet directory -/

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


theorem Clipped.same (g : Clipped m Y C h v) (u : Stored P Y C h q M v)
    (s : Batch.SameBank C Y Z) : Clipped m Z C h v := by
  induction g generalizing Z P q M with
  | point => exact .point
  | pair => exact .pair
  | fork a b k ih =>
    obtain ⟨_,_,c⟩ := u.regular rfl a
    exact .fork (mt s.pinned.mp a) b
      (fun i x => ih i x (c.stored i x) (s.sub fun _ h => h.1))
  | held p e k =>
    obtain ⟨_,_,_,_,a,_⟩ := u.separate rfl p
    refine .held (s.pinned.mpr p) ((s.read a.center).trans e) ?_
    intro i t
    rw [s.under a.center]
    exact k i t

def Proper (m : ℕ) (x : Traverse.State V K) :=
  ∀ i, Clipped m x.bank (x.part (x.m i)) (x.m i) (x.nodes (x.m i))

theorem Normal.initial (a : Normal m Y All u) : Proper m (beginFrom u Y) := by
  intro i
  change Clipped m Y (Unroll.group (Unroll.stripe u) i) _ _
  rw [Unroll.group_full]
  exact a i trivial

theorem Proper.head (a : Proper m x) (b : x.m h = h) :
    Clipped m x.bank (x.part h) h (x.nodes h) := by
  simpa only [b] using a h

end
end FastLDMI.Tier
