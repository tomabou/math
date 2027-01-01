import FastLDMI.Tier.Batch.Index
import FastLDMI.Tier.Batch.Seal

/-!
# Sparse histories at the active depth

The same shared arrays can represent many disjoint fronts. History
lists discard every entry outside the corresponding current component.
-/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Batch
open Polar Bundle Arbor Polar.Frontier Pulse
noncomputable section

variable {V K : Type} [Field K] [DecidableEq V] {h i j : V}


variable {x : Deck V K} {v : Frame V K} {F : Draft V K}
  {Y : Bin V K} {q : V → ℤ} {f : V → K} {l : ℤ}
  {b : Bed V K} {c : V → Twig V K} {P P₀ P₁ : Book V K}
  {M N A O : Polar.Change V K} {w : Disk V K}


def source (x : Deck V K) (F : Draft V K) (i : V) : Pulse (Option V) :=
  atAxis x F i none fun v h _ => do
    let d ← ref v.disk
    let b ← ref d.history
    let t ← bit b i
    test t (fun _ => putSome h) (fun _ => ref none)

def histories (d : Axis V) (x : Deck V K) (F : Draft V K) : Pulse (V → List V) :=
  bucket d (source x F)

omit [Field K] in
theorem histories_time (d : Axis V) (x : Deck V K) (F : Draft V K) :
    (histories d x F).time ≤ 8+d.len*104 := by
  refine bucket_time d (n:=64) ?_
  intro i
  refine atAxis_time x F i none (n:=40) ?_
  intro a g k
  simp only [bind_time,ref_time,test_time,bit,putSome]
  split <;> decide

omit [Field K] in
theorem source_group (x : Deck V K) (F : Draft V K) (i : V)
    (a : (source x F i).val = some h) : x.group i = h := by
  simp only [source,atAxis,bind_val,ref_val,Pulse.read] at a
  cases e : F (x.group i) <;> simp only [e,Pulse.cases,bind_val,ref_val,test_val,putSome] at a
  · contradiction
  split at a
  · exact Option.some.inj a
  contradiction

omit [Field K] in
theorem mem_history (d : Axis V) (x : Deck V K) (u : F h = some v) (i : V) :
    i ∈ (histories d x F).val h ↔ x.part h i ∧ i ∈ v.disk.history := by
  rw [histories,mem_bucket]
  by_cases p : x.part h i
  · simp only [source,atAxis_val _ _ p u,bind_val,ref_val,bit,test_val,putSome,p]
    simp
  exact iff_of_false (fun m => p (source_group x F i m)) (fun s => p s.1)

theorem mem_fresh (d : Axis V) (x : Deck V K) (u : F h = some v) (i : V) :
    i ∈ (histories d x F).val h ↔ x.part h i ∧ i ∈ (v.collect h).history := by
  rw [mem_history d _ u]
  unfold Frame.collect
  split <;> rfl

theorem mem_changed (d : Axis V) (x : Deck V K) (u : F h = some v)
    (p : x.part h (x.next h)) (i : V) :
    (x.part h i ∧ i ∈ ((build d x F).val.repack v.disk).history) ↔
      i = x.next h ∨ i ∈ (histories d x F).val h := by
  rw [mem_history d _ u]
  by_cases a : x.part h i
  · change (x.part h i ∧ i ∈ d.bits (fun j => (atAxis x F j false (historyAt d j)).val)) ↔ _
    rw [Axis.mem_bits,atAxis_val _ _ a u,historyAt_val]
    simp [a]
  have b : i ≠ x.next h := by rintro rfl; contradiction
  simp [a,b]

theorem history_growth (d : Axis V) (x : Deck V K) (u : F h = some v)
    (p : x.part h (x.next h)) {y : Deck V K} {G : Draft V K} {z : Frame V K}
    (g : G (x.next h) = some z)
    (e : y.part (x.next h) = x.part h)
    (b : z.disk = (build d x F).val.repack v.disk) :
    ((histories d y G).val (x.next h)).length ≤ ((histories d x F).val h).length+1 := by
  have m : ((histories d y G).val (x.next h)).toFinset =
      insert (x.next h) ((histories d x F).val h).toFinset := by
    ext i
    simp only [List.mem_toFinset,mem_insert,mem_history d y g,e,b,mem_changed d x u p]
  unfold histories at m ⊢
  rw [← List.toFinset_card_of_nodup (bucket_nodup d (source y G) (x.next h)),
    ← List.toFinset_card_of_nodup (bucket_nodup d (source x F) h)]
  rw [m]
  exact Finset.card_insert_le _ _

end
end FastLDMI.Tier.Batch
