import NR53.MinorRows

/-! Shared preprocessing followed by all support queries. The active and inactive witnesses have the same four-address representation. -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace NR53.Transfer
open Reel NR53.Topology UMP.Shell UMP.Shell.TreeTransfer UMP.Restore
variable {X F : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}

namespace Batch

def append (x : (ℕ × Stream) × Opt Relay) :=
  if x.2.1 then push (x.2.2.1,x.1.1,x.2.2.2) x.1.2 else x.1.2

theorem fixed_append : Fixed F append := by
  let z := Fixed.var (F := F) (X := (ℕ × Stream) × Opt Relay)
  exact z.snd.fst.branch (fixed_push
    (z.snd.snd.fst.pair (z.fst.fst.pair z.snd.snd.snd)) z.fst.snd) z.fst.snd

theorem step :
    Paid F loop (fun i => i.1.hits (current i :: back i))
      (spent (l := rows (F := F)) work) := by
  have v := (read (F := F)).seq ((Ask.paid_query.pull task).mono (fun i => (spent_eq i).ge))
  apply ((Paid.input.snd.pair v).thenFixed fixed_append minCost).congr
  intro i
  simp only [loop,task,hits,List.filterMap_cons,hit,Ask.answer]
  cases h : ((i.1.ask (current i)).lookup (i.1.S (current i))).2 with
  | none => simp [ask] at h; simp [ask,h,append,Sheet.castAnswer,option]
  | some z =>
    change _ = Reel.image _ _ (_::_)
    rw [image_cons]
    change append (_, (i.1.g.s.castAnswer ((i.1.ask (current i)).lookup
      (i.1.S (current i))).2)) = _
    rw [h]
    rfl

theorem all_queries :
    Paid F load (fun i => i.hits i.rows) (cost (F := F)) := by
  apply Reel.metered (l := rows) (f := rc) (d := fun _ => 0) (r := hits)
    low work minCost 1 _ Paid.input.snd.snd.snd _ step
  · intro i
    simp only [Nat.cast_one,one_mul,cost]
    exact le_add_of_nonneg_left (by linarith [Forest.budget i.g])
  · exact ((fixed_nil fixed_emptyQuad).paid _ low).congr (fun _ => by simp [hits])

def result (i : Batch F) := concat i.g.emitted.2 (i.hits i.rows)

theorem paid : Paid F raw result (cost (F := F)) := by
  have p : Paid F raw (fun i : Batch F => (i.g.emitted.2,i.g.assembled)) cost :=
    Paid.input.fst.seq ((Forest.both.pull g).mono
      (fun i => le_add_of_nonneg_right (Nat.cast_nonneg _)))
  have l : Paid F raw load (cost (F := F)) :=
    (Paid.input.fst.fst.fst.pair p.snd).pair Paid.input.snd
  apply (p.fst.pair (l.seq all_queries)).seq
  apply paid_concat _ _ low
  intro i
  have x := build_length i.g.s.M i.g.s.D i.g.es
  have y := sum_support i.g.s.D i.g.cover (build i.g.s.M i.g.s.D i.g.es).1
  change ((build i.g.s.M i.g.s.D i.g.es).2.length:ℝ) ≤ _
  unfold cost Forest.cost
  exact_mod_cast (by omega : (build i.g.s.M i.g.s.D i.g.es).2.length ≤
    i.g.es.length + nnz i.g.cols i.g.s.D + 1 + i.work i.rows)
end Batch

end NR53.Transfer
