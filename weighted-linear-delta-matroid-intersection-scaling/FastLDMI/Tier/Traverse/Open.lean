import FastLDMI.Tier.Traverse.Disk

/-! # The exposed partition and its strict refinement -/

open Matrix Finset LDMI
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Traverse
open Polar Arbor Unroll Inventory Pulse
noncomputable section
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K]
  {P P₀ : Book V K} {M N A : Polar.Change V K} {Y Z : Bin V K}
  {i j h : V} {l : ℤ} {f : V → K} {B : Bed V K} {c : V → Twig V K}
  {a b p q : ℕ}

variable {x y : State V K} {t : Policy} {z : View V K}
  {r : Axis V} {D : Disk V K} {v : Batch.Frame V K} {s : Entry V K}

def restoreBank (x : State V K) (h : V) (Y : Bin V K) : Bin V K :=
  .record (fun i => if x.m i = h then Y.owner i else x.bank.owner i)
    (fun i => if x.m i = h then Y.read i else x.bank.read i)
    (fun i => if x.m i = h then Y.under i else x.bank.under i)

def descend (x : State V K) (h : V) (l : ℤ) (z : View V K) : State V K :=
  ⟨opening x.toStripe h z.below.toBed z.below.nodes, restoreBank x h z.inner,
    fun i => if x.m i = h then x.depth i+l else x.depth i⟩

def write (x : State V K) (h : V) (l : ℤ) (z : View V K) : Entry V K :=
  ⟨Unroll.emit x.toStripe h l z.row z.below.toBed,z.origin,
    ⟨x.m,covers x.toStripe h,x.nodes,fun _ => x.bank,x.q,x.m,z.below.B⟩,z.frame⟩

structure Opened (t : Policy) (x : State V K) (a b : ℕ) (h : V)
    (l : ℤ) (z : View V K) : Prop where
  valid : Valid t x a b
  fixed : x.m h = h
  allowed : Allowed t x h l
  disk : ReadAt x h l z

section
omit [Fintype V] [Field K]

theorem restored (x : State V K) (h : V) (Y : Bin V K) :
    Batch.SameBank (x.part h) Y (restoreBank x h Y) :=
  fun _ u => ⟨if_pos u,if_pos u,if_pos u⟩

theorem retained (x : State V K) (h : V) (Y : Bin V K) :
    Batch.SameBank (fun i => ¬x.part h i) x.bank (restoreBank x h Y) :=
  fun _ u => ⟨if_neg u,if_neg u,if_neg u⟩

theorem new_m (u : x.m i = h) : (descend x h l z).m i = z.below.m i := if_pos u
theorem old_m (u : x.m i ≠ h) : (descend x h l z).m i = x.m i := if_neg u

end

namespace Opened
variable (w : Opened t x a b h l z)
include w

theorem positive : 0 < l := by
  obtain ⟨_,_,v⟩ := w.valid.stored w.fixed
  cases w.disk with
  | ordinary tag _ | packet tag _ _ => exact v.positive tag

theorem old :
    ∃ P₀ A N u k, Tier.Branch P₀ (x.part h) z.origin u A k z.row z.below.toBed N ∧
      Cache P₀ z.inner (x.part h) z.below N := by
  obtain ⟨_,_,v⟩ := w.valid.stored w.fixed
  exact (w.disk.link v).old

theorem sub (u : x.m i = h) : x.m (z.below.m i) = h := by
  obtain ⟨_,_,_,_,_,b,_⟩ := w.old
  exact b.low.internal u

theorem project (i : V) : x.m ((descend x h l z).m i) = x.m i := by
  by_cases e : x.m i = h
  · rw [new_m e,w.sub e,e]
  rw [old_m e,w.valid.fixed i]

theorem finer (u : (descend x h l z).m i = (descend x h l z).m j) :
    x.m i = x.m j := by rw [← w.project i,u,w.project]

theorem inside (u : x.m i = h) :
    let y := descend x h l z
    y.part (y.m i) = region (x.part h) z.below.m (z.below.m i) := by
  dsimp only
  ext j
  refine ⟨fun b => ⟨(w.finer b).trans u,?_⟩,?_⟩
  · simpa only [State.part,new_m u,new_m ((w.finer b).trans u)] using b
  exact fun v => by simp only [State.part,new_m u,new_m (show x.m j = h from v.1),v.2]

theorem outside (u : x.m i ≠ h) :
    let y := descend x h l z
    y.part (y.m i) = x.part (x.m i) := by
  dsimp only
  ext j
  refine ⟨fun b => w.finer b,fun (k : x.m j = x.m i) => ?_⟩
  simp only [State.part,old_m u,old_m (show x.m j ≠ h by rwa [k]),k]

theorem fixed_new (i : V) :
    let y := descend x h l z
    y.m (y.m i) = y.m i := by
  dsimp only
  by_cases u : x.m i = h
  · obtain ⟨_,_,_,_,_,b,_⟩ := w.old
    rw [new_m u,new_m (w.sub u),b.low.fixed _ u]
  rw [old_m u,old_m (show x.m (x.m i) ≠ h by rwa [w.valid.fixed]),w.valid.fixed]

theorem progress : Unroll.count x.toStripe < Unroll.count (descend x h l z).toStripe := by
  let y := descend x h l z
  let s := univ.image y.m
  have e : univ.image x.m = s.image x.m := by
    rw [show s = _ from rfl,image_image]
    exact congrArg (fun g => univ.image g) (funext fun i => (w.project i).symm)
  have distinct : ¬Set.InjOn x.m ↑s := by
    intro d
    obtain ⟨_,_,_,_,_,b,_⟩ := w.old
    obtain ⟨i,u,v⟩ := b.split
    have u' : x.m i = h := u
    have m : x.m z.origin = h := b.center
    have eq : y.m i = y.m z.origin :=
      d (mem_image_of_mem _ (mem_univ _)) (mem_image_of_mem _ (mem_univ _))
        (by rw [show x.m (y.m i) = _ from w.project i,
          show x.m (y.m z.origin) = _ from w.project _,u',m])
    exact v (by simpa only [y,new_m u',new_m m] using eq)
  unfold Unroll.count
  rw [e]
  exact lt_of_le_of_ne card_image_le (mt card_image_iff.mp distinct)

end Opened

end
end FastLDMI.Tier.Traverse
