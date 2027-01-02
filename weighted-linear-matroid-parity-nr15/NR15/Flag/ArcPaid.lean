import NR15.Flag.ArcRead
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 480000
noncomputable section
namespace NR15.Canvas.Arc
open NR53 NR53.Nested NR53.Nested.Grove Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ}
  {w : Grove} {i j k n h t r l d : ℕ} {s : ℝ} {x : Book F}
  {C G : Grid F} {b : Strip} {z : ι → Grove.Request F} {p : ι → ℕ}
  {H : ι → ℕ} {u : Ids}

theorem dimensions (w : Grove) (h : ℕ) (s : ℝ) :
    (w.count:ℝ) ≤ invoice s w h ∧ (w.width:ℝ) ≤ invoice s w h ∧
      (w.count:ℝ)*w.width ≤ invoice s w h := by
  have g := Arc.area w h s
  rw [overhead] at g
  exact ⟨le_trans (by rw [←sub_nonneg];ring_nf;positivity) g,
    le_trans (by rw [←sub_nonneg];ring_nf;positivity) g,
    le_trans (by rw [←sub_nonneg];ring_nf;positivity) g⟩

theorem paid_masked (P : ProductSpec F s (fun n b => b ≤ n)) (hs : 2 < s)
    (z : ι → Grove.Request F) (g : ∀ i, Short (z i).1 (H i)) :
    Paid F z (fun i => Canvas.masked (z i)) (fun i => invoice s (z i).1 (H i)) := by
  let w := fun i => (z i).1
  have c := (Paid.input (a:=z) (F:=F)).pair
    (Paid.input.fst.seq (((paid_tops w).pair (paid_roots w)).mono
      (fun i => Arc.area (w i) (H i) s)))
  have u := c.pair (c.seq (pay_cache P hs z g))
  have b : Budget (fun i => invoice s (w i) (H i)) :=
    fun i => (enough w i).trans (Arc.area ..)
  have a := Fixed.var (F:=F) (X:=State F)
  have r : Fixed F (fun x : (State F × ℕ) × ℕ => read x.1.1 x.1.2 x.2) := by circuit
  have v : Paid F (fun i => state (z i)) (fun i => run (state (z i)))
      (fun i => invoice s (w i) (H i)) :=
    a.fst.fst.fst.fst.fst.payRect a.fst.fst.fst.fst.snd r _ b (fun i => dimensions ..)
  exact (u.seq v).congr fun i => result_eq _ (g i).toSound

end NR15.Canvas.Arc

