import GMP.Time.Search.Persist

/-!
# Timing and support of cuts created in a partial round

Every new cut contains a name unlabelled at the preceding boundary.
In particular it cannot lie below any old cut in the laminar order.
-/

namespace GMP.Search.FinalRound

open GMP.Graphic UMP.HI Names Ordered.Input Change

variable {n m k i j : ℕ} {x y : Node n m}
    {A : UMP.PairMatrix Bit n m} {s : UMP.Selection m}
    {t u w : State (Node n m) Bit} {H K : Finset (Node n m)}

def Covered (t : State (Node n m) Bit) :=
  ∀ H ∈ t.cuts, ∀ z ∈ H, t.labeled z = true

structure Extension (u w : State (Node n m) Bit) (k : ℕ) : Prop where
  covered : Covered w
  old : ∀ H ∈ u.cuts, H ∈ w.cuts ∧ w.tick H = u.tick H
  fresh : ∀ H ∈ w.cuts, H ∉ u.cuts → w.tick H = k ∧ ∃ z ∈ H, u.labeled z = false

theorem Extension.nested (a : Extension u w k) (past : Covered u)
    (h : H ∈ w.cuts) (g : K ∈ u.cuts) (sub : H ⊆ K) : H ∈ u.cuts := by
  by_contra miss
  obtain ⟨_,z,mem,off⟩ := a.fresh _ h miss
  exact Bool.false_ne_true (off.symm.trans (past _ g _ (sub mem)))

theorem Edits.extension (e : Edits A s k u w) (past : Covered u) (final : valid A s w) :
    Extension u w k := by
  induction e with
  | refl =>
    exact ⟨past,fun _ h => ⟨h,rfl⟩,fun _ h no => (no h).elim⟩
  | @add t w x y d xs live prev ok act ih =>
    have ext := ih ok
    obtain ⟨b,l⟩ := act.lump ok
    have transfer := Cuts.Transfer.actual act ok l
    have carry (H) (m : H ∈ t.cuts) (z) (hz : z ∈ H) : w.labeled z = true :=
      (act.diagram ok).mono z (ext.covered _ m _ hz)
    rcases Cuts.classified act ok l with plain|new
    · refine ⟨?_,?_,?_⟩
      · rw [Covered,plain.cuts]
        exact carry
      · rw [plain.cuts,plain.times]
        exact ext.old
      rw [plain.cuts,plain.times]
      exact ext.fresh
    obtain ⟨z,mem⟩ := List.length_pos_iff_exists_mem.mp act.positive
    have into := transfer.contains mem
    have off := ((act.roster ok).exactNew _).mp mem |>.2
    have outside : Cuts.region w b ∉ t.cuts := fun old =>
      Bool.false_ne_true (off.symm.trans (ext.covered _ old _ into))
    refine ⟨?_,?_,?_⟩
    · intro H m a ha
      rw [new.cuts] at m
      rcases Finset.mem_insert.mp m with rfl|old
      · obtain ⟨same,ne⟩ := Cuts.mem_region.mp ha
        by_contra falseLabel
        have wait := final.2.2.1.tracked.names.waiting a (Bool.not_eq_true _ |>.mp falseLabel)
        exact ne (wait.symm.trans same)
      exact carry H old a ha
    · intro H m
      obtain ⟨old,time⟩ := ext.old _ m
      have ne : H ≠ Cuts.region w b := fun e => outside (e ▸ old)
      rw [new.cuts,new.times,ite_eq_right ne,time]
      exact ⟨Finset.mem_insert_of_mem old,rfl⟩
    intro H m no
    rw [new.cuts] at m
    rcases Finset.mem_insert.mp m with rfl|old
    · have blank : u.labeled z = false := by
        cases h : u.labeled z with
        | false => rfl
        | true => exact Bool.false_ne_true (off.symm.trans (prev.labeled h)) |>.elim
      rw [new.times,ite_eq_left rfl,act.callInfo.1]
      exact ⟨rfl,z,into,blank⟩
    have ne : H ≠ Cuts.region w b := fun e => outside (e ▸ old)
    rw [new.times,ite_eq_right ne]
    exact ext.fresh _ old no

end GMP.Search.FinalRound
