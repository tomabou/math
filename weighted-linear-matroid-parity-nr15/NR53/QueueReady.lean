import NR53.QueueCost
import NR53.ArmKeys

/-! Permutation, ordering and equality of the exact stored arrays.
The retiring name uses a positive one-based tag, zero means reuse. -/
set_option autoImplicit false
namespace NR53.Ordinary.HI
open Finset UMP.HI UMP.HI.Config
variable {V F : Type} [DecidableEq V] [Fintype V] [Field F] [DecidableEq F]
  {s : UMP.HI.State V F} {c : Config V}
  {x y u v z : V} {p q : List V} {f : UMP.HI.Fork V} {k : ℕ}

variable {e : V → ℕ} {a : ArmIndex} {j : ℕ} {t : UMP.HI.State V F}

omit [Fintype V] [Field F] [DecidableEq F] in
theorem SortedKeys.sorted (q : SortedKeys e a j c t f) (nd : (entrances t f.arms).Nodup) :
    arrange a j (Tape.raw e (entrances t f.arms)) = Tape.raw e (t.batch c f) :=
  Tape.order_raw (q.increasing nd) (batch_perm c t nd).symm

omit [Fintype V] [Field F] [DecidableEq F] [DecidableEq V] in
theorem not_retired (quiet : s.Quiet) (l : s.labeled x = false) : s.retired x = false :=
  Bool.eq_false_iff.mpr fun v => Bool.noConfusion (l.symm.trans (quiet x v))

theorem reuse_keys (bank : c.Bank) (scan : c.MergeScan s k x y)
    (found : s.fork x y = some f) (ne : f.left ≠ f.right)
    (g : Named e c s a) (act : s.Available) (ord : SlotOrder s) (quiet : s.Quiet) :
    SortedKeys e a 0 c s f := by
  refine make_keys bank scan found g act ord rfl (fun _ _ _ _ => Iff.rfl) ?_ ?_
  · intro i h
    simp [drops,not_retired quiet (in_entrances.mp h).2]
  · intro i
    rw [UMP.HI.Config.merge,found]
    simp only [ite_eq_right ne]
    rfl

theorem pivot_keys (bank : c.Bank) (scan : c.MergeScan s k x y)
    (found : s.fork x y = some f) (m : c.NewArm s f z)
    (g : Named e c s a) (act : s.Available) (ord : SlotOrder s) (quiet : s.Quiet) :
    SortedKeys e a (e z+1) c (s.pivot (c.step s f z)) f := by
  have sp := bank.beforeChart.space s scan.step.ready.good
  have r := (scan.found bank found).1
  refine make_keys bank scan found g act ord (pivot_ready r sp z)
    (fun _ i _ l => parent_le bank scan found m i l) ?_ ?_
  · intro i h
    change drops (e z+1) (e i) = (s.retired i || (i == z))
    apply Bool.eq_iff_iff.mpr
    simp [drops,not_retired quiet (in_entrances.mp h).2,g.inj.eq_iff]
    exact eq_comm
  · intro i
    rw [m.merge found]
    rfl

theorem arrange_pivot (bank : c.Bank) (scan : c.MergeScan s k x y)
    (found : s.fork x y = some f) (m : c.NewArm s f z)
    (g : Named e c s a) (act : s.Available) (ord : SlotOrder s) (quiet : s.Quiet) :
    arrange a (e z+1) (Tape.raw e (entrances s f.arms)) =
      Tape.raw e ((s.pivot (c.step s f z)).batch c f) := by
  have sp := bank.beforeChart.space s scan.step.ready.good
  have eq := pivot_ready (scan.found bank found).1 sp z
  rw [← eq]
  exact (pivot_keys bank scan found m g act ord quiet).sorted (eq.symm ▸ earning bank scan found)

end NR53.Ordinary.HI
