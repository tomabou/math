import NR53.ClassWrite
import NR53.ReelFilter

/-! One retained physical address per class, in the order of its first occurrence. -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace NR53.Transfer
open Reel NR53.Topology UMP.Shell UMP.Shell.TreeTransfer UMP.Restore
variable {X F : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
open UMP.Shell.TreeTransfer.Twins
variable {P Q C : Type}
open Beta TreeBasis
namespace Partition
variable (p : Partition)

def names := Reel.image 0 p.tag p.ids
theorem represented : p.names = Reel.image 0 p.addr p.reps := by
  have t : p.reps.map (p.tag ∘ p.label) = p.reps.map p.addr :=
    List.map_congr_left (fun i m => congrArg _ ((p.selected i).mp m))
  have eq (f : p.P → ℕ) : Reel.image 0 f p.reps = Reel.image 0 id (p.reps.map f) := by
    rw [remap];rfl
  rw [names,ids,remap,eq,t,remap]
  rfl

theorem paid_names : Paid F raw names cost := by
  let z := Fixed.var (F := F) (X := ((Mem ℕ × Data ℕ) × Mem ℕ) × ℕ)
  apply (Paid.input.pair paid_back).seq
  have a : Paid F (fun i => (i.raw,i.back)) (fun i => Reel.image 0 i.addr i.reps) cost := by
    apply Reel.filter (l := ps) (f := addr)
      (m := fun i p => decide (i.root p = i.addr p)) low cap Paid.input.fst.snd
      (Fixed.num 0) ((z.fst.snd.get z.snd).eq z.snd)
    intro i u _
    simp only [i.got]
  exact a.congr (fun i => i.represented.symm)

theorem paid : Paid F raw (fun i => (i.store,i.back,i.names)) cost :=
  paid_store.pair (paid_back.pair paid_names)

/-! An address is present exactly when its class has a first physical occurrence. -/
theorem exists_iff (i : ℕ) : (p.store i).1 = true ↔ i ∈ Set.range p.key := by
  change (p.atKey i).isSome = true ↔ _
  rw [atKey,lookup,List.find?_isSome]
  simp [p.full,Set.mem_range]

theorem of_id (q : p.Q) : (p.store q.val).2 = p.tag q :=
  congrArg Prod.snd (p.used q)

end Partition

end NR53.Transfer
