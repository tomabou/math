import NR53.GroveRun
import NR15.Run.Compile
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Canvas

open NR53 NR53.Nested NR53.Nested.Grove Finset
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ}
  {w : Grove} {i j k n h t r : ℕ} {s : ℝ} {x : Book F}
  {C G : Grid F}

def visits (w : Grove) (i : ℕ) :=
  (range w.count).filter fun j => w.mask j i

structure Short (w : Grove) (h : ℕ) : Prop extends w.Sound where
  bound : ∀ i < w.width, #(visits w i) ≤ h

theorem Short.volume (z : Short w h) :
    ∑ j ∈ range w.count, #(w.area j) ≤ w.width*h := by
  simp only [area,card_filter]
  rw [sum_comm]
  refine le_trans (sum_le_sum (g:=fun _ => h) fun i a => ?_) ?_
  · exact (card_filter ..).symm.le.trans (z.bound i (mem_range.mp a))
  · simp

theorem Short.length (z : Short w h) (a : t < w.roots.1) : (w.piece t).len ≤ h := by
  let l := w.roots.2 t
  let u := (w.chain l).slot 0
  have b : 0 < (w.chain l).len := nonempty a
  obtain ⟨v,c⟩ := is_slot b
  have e := z.has u v
  change (w.chain l).len ≤ _
  rw [← card_range (w.chain l).len]
  refine le_trans ?_ (z.bound _ (mem_range.mp (mem_filter.mp e).1))
  apply card_le_card_of_injOn (w.chain l).slot
  · intro j f
    have p := mem_range.mp f
    obtain ⟨m,k⟩ := is_slot p
    have y := z.toSound.inside v m (c.trans k.symm) (along (Nat.zero_le _) p) e
    exact mem_filter.mpr ⟨mem_range.mpr m,(mem_filter.mp y).2⟩
  · exact fun i m j n g =>
      (enumerate_spec (fun i => decide (w.tops i = l)) w.count).inject
        _ (mem_range.mp m) _ (mem_range.mp n) g

theorem Short.degree (z : Short w h) (a : t < w.roots.1) :
    (w.piece t).d ≤ #w.live + 2*h :=
  (z.toSound.degree _).trans (Nat.add_le_add (card_filter_le _ _) (Nat.mul_le_mul_left _ (z.length a)))


end NR15.Canvas
