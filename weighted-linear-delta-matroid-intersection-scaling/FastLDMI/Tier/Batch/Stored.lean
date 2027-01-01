import FastLDMI.Tier.Batch.Table

/-! # The shared arrays agree on every active component -/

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


variable [Fintype V]

def replacement (x : Deck V K) (h : V) (v : Frame V K) :=
  (((v.collect h).switch h (x.next h)).absorb (x.part h) (x.next h) x.H)

theorem build_agrees (d : Axis V) (x : Deck V K) (t : F h = some v) :
    SameDisk (x.part h) (replacement x h v) ((build d x F).val.repack v.disk) := by
  have i : (v.collect h).initial = v.disk.initial ∧
      (v.collect h).first = v.disk.first ∧
      (v.collect h).length = v.disk.length ∧
      (v.collect h).row = v.disk.row ∧
      (v.collect h).low = v.disk.low ∧
      (v.collect h).base = v.disk.base ∧
      (v.collect h).linear = v.disk.linear ∧
      (v.collect h).history = v.disk.history := by
    unfold Frame.collect
    split <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨i,a,l,r,g,q,u,e⟩ := i
  refine ⟨i.symm,a.symm,l.symm,r.symm,g.symm,?_,?_,?_,?_⟩
  · intro i p
    change (atAxis x F i 0 (baseAt d i)).val = flipPrice (v.collect h).base (pattern (x.next h) h) i
    rw [atAxis_val _ _ p t,baseAt_val,q]
  · intro i j p _
    change (atAxis x F i 0 (linearAt d (rows d x F).val i j)).val =
      (v.collect h).linear i j + Star.unitVec K (x.next h) i *
        rowSum (x.part h) (x.next h) x.H (v.collect h).linear j
    rw [atAxis_val _ _ p t,linearAt_val,rows_val d _ t,Star.delta,u]
    split <;> simp
  · intro i j p _
    change (atAxis x F i 0 (skewAt d x i j)).val =
      adjust (x.next h) (x.H (x.next h))
        (clean (x.next h) x.H + (v.collect h).skew) i j
    rw [atAxis_val _ _ p t,skewAt,bind_val,ref_val,interaction_val]
  intro i p
  change i ∈ d.bits (fun z => (atAxis x F z false (historyAt d z)).val) ↔
    i ∈ insert (x.next h) (v.collect h).history
  rw [Axis.mem_bits,atAxis_val _ _ p t,historyAt_val,mem_insert,e]

theorem build_file (d : Axis V) (m : F h = some v)
    (w : File P P₀ v.under (x.part h) h x.q M l (v.collect h) A N)
    (upd : Update (x.part h) h (x.next h) P P₁ x.q q)
    (s : Switch (x.part h) h (x.next h) M O)
    (a : LegalContact (x.part h) q x.H)
    {T : Polar.Change V K} (r : ActContact (x.part h) O T x.H) :
    File P₁ P₀ v.under (x.part h) (x.next h) q T l
      ((build d x F).val.repack v.disk) A N :=
  ((w.switch upd s).absorb a r).repack (build_agrees d _ m)

end
end FastLDMI.Tier.Batch
