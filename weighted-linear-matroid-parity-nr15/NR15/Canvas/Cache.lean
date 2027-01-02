import NR15.Canvas.Place
import NR15.Canvas.Total
import NR15.Canvas.Column
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Canvas

open NR53 NR53.Nested NR53.Nested.Grove Finset
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ}
  {w : Grove} {i j k n h t r : ℕ} {s : ℝ} {x : Book F}
  {C G : Grid F}
variable {b : Strip} {z : ι → Grove.Request F} {p : ι → ℕ}
variable {H : ι → ℕ}

def invoice (w : Grove) (h : ℕ) (s : ℝ) :=
  solveCost w h s + (w.width:ℝ)*h*reach w h

theorem pay_fill (P : ProductSpec F s (fun n b => b ≤ n)) (hs : 2 < s)
    (z : ι → Grove.Request F) (g : ∀ i, Short (z i).1 (H i)) :
    Paid F (fun i => load (z i)) (fun i => fill (z i).1 (z i).2.1 (z i).2.2 (z i).1.roots.1)
      (fun i => solveCost (z i).1 (H i) s) := by
  let n := fun i => (z i).1.roots.1
  let h := fun i => fill (z i).1 (z i).2.1 (z i).2.2
  let U := fun i => pieceCost s (z i).1
  let T := fun i => solveCost (z i).1 (H i) s
  let x := fun i => load (z i)
  have b : Budget T := fun i =>
    (enough (fun i => (z i).1) i).trans (small ..)
  have a := Fixed.var (F:=F) (X:=Grove.Loaded F)
  have q : Fixed F (fun _ : Grove.Loaded F => blank F) := by unfold blank; circuit
  have c : ∀ i j, j < n i → 1 ≤ U i j :=
    fun _ _ _ => (le_add_of_nonneg_left (by positivity)).trans (piece_min ..)
  refine Paid.amortized (n:=n) (s:=h) (U:=U) b c 1
    (fun i => by rw [Nat.cast_one,one_mul]; exact total (g i) hs.le) (a.snd.snd.fst.paid x b)
    (q.empty.paid x b) ?_
  let y := fun j : Tick n => ((x j.1,j.2.val),h j.1 j.2.val)
  have l : Budget (fun j : Tick n => U j.1 j.2.val) := fun j => c _ _ j.2.isLt
  have u := Paid.input (F:=F) (a:=y) (T:=fun j => U j.1 j.2.val)
  have v := u.fst.seq (paid_piece P hs (fun j : Tick n => z j.1)
    (fun j => j.2.val) (fun j => j.2.isLt))
  have k := Fixed.var (F:=F) (X:=((Grove.Loaded F × ℕ) × Mem (Entry F)) × Entry F)
  exact (u.pair v).thenFixed
    (k.fst.snd.put (k.fst.fst.fst.snd.snd.snd.get k.fst.fst.snd) k.snd) l


end NR15.Canvas
