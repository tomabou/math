import FastLDMI.Window.Carry.History

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Tier Tier.Sectional Motion Conform Canopy
noncomputable section
namespace Carry
open Patch Foil MM
open Gain (full)
open Arms.Dag (steps)
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {i j h k r : V} {E F J t : Finset V} {m σ : V → V} {owner : V → Option V} {q : V → ℤ}
  {l u θ c : ℤ} {f g : V → K} {P : Book V K} {Y : Tier.Bin V K}
  {A B X Z : Matrix V V K} {M N L : Polar.Change V K}
  {x y z w o : Store V K} {v : Axis V} {n b e d : ℕ}
  {C R T : V → Prop} {a : V → Twig V K} {p p' : Twig V K}
  {D δ δ' : Decision V K} {order : List V} {b₀ : Bed V K} {κ : ℕ} {π : Foil.Plate V K} {ρ : V → V → MM.Result K}

open Queue
variable {flag : Bool} {il : List V} {a₀ p₀ : Slot V K} {slots : List (Slot V K)}

variable (z₀ : Tier.Move P Y x L D u θ)
include z₀

theorem rising (p : h ∈ Motor.consumed x.m D) (f : V → K) :
    Current (full D) x.m (token true x.m f h) := by
  obtain ⟨a,b⟩ := Motor.mem_consumed.mp p
  have v := (Gain.root.mp (Gain.joins_mark z₀ b)).1
  exact ⟨rfl,a,fun _ => (Gain.group_full z₀ (z₀.consistent h)).mp v,fun _ => rfl⟩

theorem falling (p : h ∈ Motor.opened (compose P.mate x D u)) (f : V → K) :
    Current (full D) x.m (token false (compose P.mate x D u).m f h) := by
  obtain ⟨a,y,g,b⟩ := Motor.mem_opened.mp p
  have q : D.mode h ≠ .full := by
    intro t; rw [Patch.closed_full z₀ t] at b; contradiction
  obtain ⟨w,r⟩ := z₀.old_region a (.inr q)
  refine ⟨?_,w,Iff.intro (by simp [token]) (fun e => (q (Gain.mem_full.mp e)).elim)⟩
  change family (rename x D) h = family x.m h
  ext i; rw [family_mem,family_mem];exact (congrFun r i).symm.to_iff

structure Registry (x : Store V K) (D : Decision V K) (z : Store V K) (f : V → K)
    (slots : List (Slot V K)) : Prop where
  order : Room slots 2
  length : slots.length = (Motor.consumed x.m D).card + (Motor.opened z).card
  now : ∀ a ∈ slots, Current (full D) x.m a
  matrix : Queue.forward slots = (undo z).forward * (pending x.m (part (Motor.consumed x.m D) x.m f)).forward

def both (z : Store V K) (m : V → V) (f : V → K) (up down : List V) :=
  down.map (token false z.m (undo z).row) ++ up.map (token true m f)

theorem combine (f : V → K) {up down : List V} (a : up.Nodup)
    (b : up.toFinset = Motor.consumed x.m D) (p : down.Nodup)
    (q : down.toFinset = Motor.opened (compose P.mate x D u)) :
    let z := compose P.mate x D u
    Registry x D z f (both z x.m f up down) := by
  let z := compose P.mate x D u
  have r : ∀ i ∈ up, i ∈ Motor.consumed x.m D := by simpa [← b]
  have s : ∀ i ∈ down, i ∈ Motor.opened z := by unfold z;simpa [← q]
  have w : ∀ i ∈ up, x.m i = i := fun i t => (Motor.mem_consumed.mp (r _ t)).1
  have t : ∀ i ∈ down, z.m i = i := fun i t => (Motor.mem_opened.mp (s _ t)).1
  refine ⟨?_,?_,?_,?_⟩
  · apply (room false _ p t).append (room true _ a w)
    intro a v b h
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp v
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
    intro y; contradiction
  · rw [both,List.length_append,List.length_map,List.length_map,
      ← b,← q,List.toFinset_card_of_nodup a,List.toFinset_card_of_nodup p,Nat.add_comm]
  · intro a y
    rcases List.mem_append.mp y with h|h
    · obtain ⟨i,e,rfl⟩ := List.mem_map.mp h;exact falling z₀ (s i e) _
    obtain ⟨i,e,rfl⟩ := List.mem_map.mp h;exact rising z₀ (r i e) _
  rw [both,Queue.forward_append,revert_tokens (Patch.pending z₀).fixed p q,
    compress _ _ _ z₀.old_fixed a,b]

end Carry

end
end FastLDMI.Gliding
