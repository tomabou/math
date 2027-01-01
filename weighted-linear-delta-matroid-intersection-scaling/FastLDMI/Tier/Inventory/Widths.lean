import FastLDMI.Tier.Inventory.Redeem
import FastLDMI.Tier.Batch.History
import FastLDMI.Tier.Emit.Fetch

/-! # The paid widths equal those read by the two compactors -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Inventory
open Polar Arbor Batch
noncomputable section

variable {V K U : Type} [DecidableEq V] [Fintype V]
  {C D L R : V → Prop} {Y Z : Bin V K} {d : Disk V K}
  {i j h : V} {m a b p q : ℕ}

variable {x : Deck V K} {v : Frame V K} {F : Draft V K} {r : Axis V}
    {n : ℕ} {e : V ≃ Fin n}


open MM MM.Schur Emit

theorem component_size (x : Deck V K) (e : V ≃ Fin n) (h : V) :
    (component x e h).size = size (x.part h) := by
  rw [size_span (local_span x e h),Fintype.card_fin]

theorem width_size [Field K] (x : Deck V K) (e : V ≃ Fin n) (h : V) (v : Frame V K) :
    (history x e h v).size = width (x.part h) (v.collect h) := by
  let z := history x e h v
  have q : Chosen (exceptional x e h (v.collect h)) z.index := compact_chosen _
  have s : Span (fun i => x.part h i ∧ i ∈ (v.collect h).history) (e.symm ∘ z.index) := by
    refine ⟨e.symm.injective.comp q.injective,fun i => ?_,fun j k => ?_⟩
    · exact (exception_eq ..).mp (mem_mask.mp ((q.range _).mpr ⟨i,rfl⟩))
    have a : e j ∈ MM.Schur.mask (exceptional x e h (v.collect h)) := by
      rw [mem_mask,exception_eq,e.symm_apply_apply]
      exact k
    obtain ⟨i,y⟩ := (q.range _).mp a
    exact ⟨i,by rw [Function.comp_apply,y,e.symm_apply_apply]⟩
  rw [width,size_span s,Fintype.card_fin]

theorem width_gather [Field K] (r : Axis V) (x : Deck V K) (t : F h = some v) :
    width (x.part h) (v.collect h) = ((histories r x F).val h).length := by
  have s : Span (fun i => x.part h i ∧ i ∈ (v.collect h).history)
      ((histories r x F).val h).get := by
    refine ⟨List.nodup_iff_injective_get.mp (bucket_nodup ..),fun i => ?_,fun j p => ?_⟩
    · exact (mem_fresh r x t _).mp (List.get_mem _ _)
    exact List.mem_iff_get.mp ((mem_fresh r x t _).mpr p)
  rw [width,size_span s,Fintype.card_fin]

theorem width_le (d : Disk V K) (C : V → Prop) : width C d ≤ size C :=
  size_mono fun _ p => p.1

theorem width_zero (t : d.history = ∅) : width C d = 0 := by
  classical
  unfold width size
  simp [t]

theorem width_step [Field K] (r : Axis V) (x : Deck V K) (t : F h = some v)
    (p : x.part h (x.next h)) :
    width (x.part h) ((build r x F).val.repack v.disk) ≤ width (x.part h) (v.collect h)+1 := by
  classical
  rw [width_gather r x t]
  let l := (histories r x F).val h
  have q : l.Nodup := bucket_nodup ..
  change _ ≤ l.length+1
  rw [← List.toFinset_card_of_nodup q]
  refine le_trans (Finset.card_le_card ?_) (card_insert_le (x.next h) l.toFinset)
  intro i k
  simp only [mem_filter,mem_univ,true_and,mem_changed r x t p] at k
  simpa only [mem_insert,List.mem_toFinset,l] using k
end
end FastLDMI.Tier.Inventory
