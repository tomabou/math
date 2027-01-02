import NR15.Flag.ArcPayment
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

def packet (v : Grove.Request F) (t : ℕ) : Data F :=
  (emit (v.1.piece t) v.2.1 v.2.2,sites v.1 t)

def span (s : ℝ) (w : Grove) (t : ℕ) :=
  wideTime s (w.piece t).d ((w.piece t).d + (sites w t).1)

def units (s : ℝ) (w : Grove) (t : ℕ) :=
  pieceCost s w t + span s w t

theorem least (w : Grove) (s : ℝ) (t : ℕ) : pieceCost s w t ≤ units s w t :=
  le_add_of_nonneg_right (by unfold span wideTime;positivity)

theorem pay_sites (z : ι → Grove.Request F) (p : ι → ℕ)
    (b : Budget T) (h : ∀ i, ((z i).1.width:ℝ) ≤ T i) :
    Paid F (fun i => (load (z i),p i)) (fun i => sites (z i).1 (p i)) T := by
  let A := Loaded F × ℕ
  have a := Fixed.var (F:=F) (X:=A)
  have y := Fixed.var (F:=F) (X:=A × ℕ)
  have k := y.fst.fst.snd.snd.snd.get y.fst.snd
  exact a.fst.fst.fst.fst.snd.enumerate
    (((y.fst.fst.fst.fst.snd.snd.fst.get k).get y.snd)) (fun i => (load (z i),p i)) b h

theorem pay_packet (P : ProductSpec F s (fun n b => b ≤ n)) (hs : 2 < s)
    (z : ι → Grove.Request F) (p : ι → ℕ) (g : ∀ i, p i < (z i).1.roots.1) :
    Paid F (fun i => (load (z i),p i))
      (fun i => block (packet (z i) (p i)))
      (fun i => units s (z i).1 (p i)) := by
  have l := fun i => least (z i).1 s (p i)
  have q := (Canvas.paid_piece P hs z p g).mono l
  have a (i) : ((z i).1.width:ℝ)+1 ≤ pieceCost s (z i).1 (p i) := by
    have h := ((z i).1.piece (p i)).load_ge.trans (flat s _)
    refine le_trans ?_ (h.trans (le_add_of_nonneg_right (by positivity)))
    apply add_le_add_left
    exact Nat.cast_le.mpr ((z i).1.piece (p i)).width_le
  have b : Budget (fun i => units s (z i).1 (p i)) :=
    fun i => (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans ((a i).trans (l i))
  have r := pay_sites z p b fun i =>
    (le_add_of_nonneg_right zero_le_one).trans ((a i).trans (l i))
  have d : ∀ i, 0 < (packet (z i) (p i)).1.2.1.d :=
    fun i => (Nat.zero_le _).trans_lt (Strip.loc_lt (nonempty (g i)))
  refine (q.pair r).seq ((pay_block P hs.le _ d).mono ?_)
  exact fun i => le_add_of_nonneg_left (zero_le_one.trans
    ((le_add_of_nonneg_left (Nat.cast_nonneg _)).trans (a i)))

end NR15.Canvas.Arc

