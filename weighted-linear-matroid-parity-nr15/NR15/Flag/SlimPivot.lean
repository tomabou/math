import NR53.SparsePressInvoice
import NR53.SparsePressThinned

/-! The restart's effective grid, its tie-breaking order and the next
control surface are computed directly from the control surface. The
history of eliminated quadratic arrays is never given to this code. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Restart
open NR53.Phys NR53.Front Refill Phase Postorder Postorder.Split
open Pages.Compressed NR53.Phys.Reader.Collect.Balance
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {δ : ℝ}

set_option maxHeartbeats 1100000

theorem control_calculation (h : 0 < δ) (a : I → Sheet F) (g : ∀ i, Supported (a i)) :
    Paid F (fun i => limited (a i)) (fun i => finalRanks (a i)) (fun i => pressTime δ (a i)) := by
  let U := fun i => openTime (a i)
  let N := fun i => tickets (a i).1
  have p : Budget U := fun i => (open_bounds _).1
  have b := fun i => control_backed (g i).ready
  have s := (control_input a (fun i => (g i).runs)).congr
    (fun i => (control_sparse (a i)).symm)
  have r (i) : (compileJob (normInput (limited (a i)))).count ≤ N i := by
    rw [control_normal]
    exact direct_size _ _
  have e := paid_ranks_given h _ b U N p r s
  simp only [control_price,finalRanks,control_normal] at e
  exact e

open Nested Restitch in
theorem control_order (h : 0 < δ) (a : I → Sheet F) (g : ∀ i, Supported (a i)) :
    Paid F (fun i => limited (a i)) (fun i => rank (a i)) (fun i => afterTime δ (a i)) := by
  let z := fun i => ((sent (a i)).1.size,(copy (sent (a i))).1)
  have room := fun i => after_room h (g i).ready.1
  have b : Budget (fun i => afterTime δ (a i)) := fun i => (g i).one h
  have r := ((control_calculation h a g).mono (fun i => (room i).1)).congr
    (fun i => (final_ranks_eq _ (g i).sizes).symm)
  have k := fun i => (g i).ready
  have l := fun i => (g i).runs
  have y := (control_full h a k l).fst.mono (fun i => (room i).1)
  have c := (control_handed h a k l (fun i => (g i).valid)).fst.fst.fst
  have w : Paid F (fun i => limited (a i)) z (fun i => afterTime δ (a i)) :=
    y.fst.fst.fst.fst.pair c
  refine (w.pair r).seq (pay_cropped z b (fun i =>
    (le_add_of_nonneg_right zero_le_one).trans (visit_room_after h (k i).1)) ?_)
  intro i
  apply le_trans _ (room i).2.1
  change (((sent (a i)).1.size+1:ℕ):ℝ) ≤ _
  rw [Nat.cast_add,Nat.cast_one,linear]
  gcongr
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)

theorem control_grid (h : 0 < δ) (a : I → Sheet F) (g : ∀ i, Supported (a i)) :
    Paid F (fun i => limited (a i)) (fun i => grid (a i)) (fun i => afterTime δ (a i)) := by
  have q := fun i => (g i).valid
  have v := (control_handed h a (fun i => (g i).ready) (fun i => (g i).runs) q).fst
  exact v.seq ((final_from_short (square_product F δ h) (by linarith)
    (fun i => component (a i)) q).mono (fun i => (after_room h (g i).ready.1).2.2))

open Phys.Uncut in
theorem control_surface (h : 0 < δ) (a : I → Sheet F) (g : ∀ i, Supported (a i)) :
    Paced F (fun i => limited (a i)) (fun i => reduced (resume (a i)).1)
      (fun i => afterTime δ (a i)) (fun i => readFactor (a i)) := by
  let U := fun i => afterTime δ (a i)
  let Q := fun i => readFactor (a i)
  let z := fun i => limited (a i)
  have b : Budget U := fun i => (g i).one h
  have k := fun i => (g i).ready
  have q := fun i => (g i).valid
  have p := control_handed h a k (fun i => (g i).runs) q
  have y := p.snd
  have d : Paid F z (fun i => directory (a i)) U := p.seq
    ((Fast.paid_ready (fun i => component (a i))).mono (fun i => tape_room_after h (k i).1))
  have w := Fast.Frozen.thin_towers (fun i => Fast.parts (handed (a i)))
    (fun i => Fast.from_sheet (q i))
  have f := (d.paced Q).seq (w.mono (fun i => (Fast.time_le (component (a i))).trans
    ((Contacts.Remap.Runs.Short.tape_room _ _).2.1.trans (tape_room_after h (k i).1))))
  have v := d.seq (Fast.paid_headers _ b (fun i =>
    (le_add_of_nonneg_right zero_le_one).trans (visit_room_after h (k i).1)))
  simp only [fun i => (dir_valid (q i)).2.1,fun i => (dir_valid (q i)).2.2] at v
  have t := y.thenFixed fix_boardTail b
  have m := t.fst.pair (v.fst.pair (t.snd.pair y.snd.snd))
  have x := Fixed.var (F:=F) (X:=Front.Data F)
  have core := (((m.thenFixed (Fast.Frozen.fixed_thin x) b).pair v.snd).pair y.snd.fst.snd.snd).paced Q
  have u := (y.fst.fst.fst.snd.fst.pair y.snd.fst).paced Q
  exact (core.pair f).pair u

end NR53.Branched.Restart

