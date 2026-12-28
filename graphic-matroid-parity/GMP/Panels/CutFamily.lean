import GMP.Panels.CutDrain
import GMP.Panels.Ancestry

/-!
# Excluded positions in a laminar family

Activation is independent of the color registry. An inactive
opening can be skipped because its entire interval is inactive.
-/

namespace GMP.Panels.Cuts

open GMP.Cost Colors Dispatch Stack Commit Finset Ancestry

structure Forest where
  records : Array CutAt
  limit : ℕ
  proper : ℕ → Prop
  node : ℕ → CutAt
  stored : ∀ i, proper i → records[i]? = some (node i)
  bounds : ∀ i, proper i → (node i).start < (node i).stop ∧ (node i).stop ≤ limit
  nest : ∀ i, proper i → ∀ j, proper j → (node i).start ≤ (node j).start →
    (node j).start < (node i).stop → (node j).stop ≤ (node i).stop

def Within (c : CutAt) (x : ℕ) := c.start ≤ x ∧ x < c.stop

instance (c : CutAt) (x : ℕ) : Decidable (Within c x) := by unfold Within; infer_instance

structure Bound (F : Forest) (a : Links) (U : Finset ℕ) : Prop where
  list : Sorted a U
  size : a.size = F.limit
  closed : ∀ i, F.proper i → ¬ Live a (F.node i).start →
    ∀ x, Within (F.node i) x → ¬ Live a x

structure Shrunk (a b : Links) : Prop where
  size : b.size = a.size
  less : ∀ x < a.size, Live b x → Live a x

variable {S : Type} {n i j x : ℕ} {F : Forest} {a b c : Links} {U V : Finset ℕ}
  {f : Map n} {q : Directory S}

theorem Bound.start (F : Forest) : Bound F (Array.replicate F.limit 0) (range (F.limit+1)) := by
  refine ⟨initial _,Array.size_replicate,?_⟩
  intro k hk no
  have h := F.bounds _ hk
  exact (no (by simp [Live,read,h.1.trans_le h.2])).elim

theorem Bound.changed (k : Bound F a U) (cut : F.proper i) (ok : Sorted b V)
    (h : Hidden a b (F.node i).start (F.node i).stop) : Bound F b V := by
  refine ⟨ok,h.1.trans k.size,?_⟩
  intro j proper off x inside l
  have small : x < a.size := inside.2.trans_le ((F.bounds _ proper).2.trans_eq k.size.symm)
  obtain ⟨old,miss⟩ := (h.2 x small).mp l
  have start : (F.node j).start < a.size := inside.1.trans_lt small
  apply off
  rw [h.2 _ start]
  refine ⟨by_contra fun ne => k.closed _ proper ne _ inside old,?_⟩
  intro first
  exact miss ⟨first.1.trans inside.1,inside.2.trans_le (F.nest i cut j proper first.1 first.2)⟩

theorem Shrunk.refl (a : Links) : Shrunk a a := ⟨rfl,fun _ _ h => h⟩

theorem Shrunk.trans (l : Shrunk a b) (r : Shrunk b c) : Shrunk a c :=
  ⟨r.size.trans l.size,fun _ hx h => l.less _ hx (r.less _ (hx.trans_eq l.size.symm) h)⟩

def deleted (a b : Links) := (range a.size).filter fun x => Live a x ∧ ¬ Live b x
def lost (f : Map n) (a b : Links) := (deleted a b).biUnion fun x => ids (f x)

theorem mem_deleted : x ∈ deleted a b ↔ x < a.size ∧ Live a x ∧ ¬ Live b x := by
  simp [deleted]

@[simp] theorem lost_self (f : Map n) (a : Links) : lost f a a = ∅ := by
  simp [lost,deleted]

theorem Shrunk.lost (l : Shrunk a b) (r : Shrunk b c) (f : Map n) :
    Cuts.lost f a c = Cuts.lost f a b ∪ Cuts.lost f b c := by
  have e : deleted a c = deleted a b ∪ deleted b c := by
    ext x
    simp only [mem_union,mem_deleted,l.size]
    by_cases h : x < a.size
    · have k := l.less x h
      have t := r.less x (h.trans_eq l.size.symm)
      tauto
    · simp [h]
  simp only [Cuts.lost,e,union_biUnion]

theorem Erased.collect {z : Run Removal} {e : ℕ} (h : Erased a U i e z)
    (lim : e ≤ a.size) (f : Map n) : Cuts.collect f z.1.2.toList = lost f a z.1.1 := by
  have eq : z.1.2.toList.toFinset = deleted a z.1.1 := by
    ext x
    rw [List.mem_toFinset,h.members,mem_deleted]
    by_cases small : x < a.size
    · rw [h.hidden.2 _ small]; tauto
    · have hi : ¬ x < e := by omega
      simp [small,hi]
  rw [Cuts.collect,lost,eq]

end GMP.Panels.Cuts
