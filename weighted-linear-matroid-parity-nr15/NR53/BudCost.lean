import NR53.VisitFrame
import NR53.BindCost

/-! The long list is allocated only in the branch scanning all axes.
The other branch reads the short list already in the state. -/
set_option autoImplicit false
namespace NR53.Ordinary.HI
variable {F : Type} [Field F] [DecidableEq F]
variable {I : Type*} {X : Type} {T U : I → ℝ}

theorem paid_lane (n : I → ℕ) (p : I → Pin) (l : I → Ids)
    (h : Budget T) (lim : ∀ i, ((lane (n i) (p i) (l i)).1:ℝ) ≤ T i) :
    Paid F (fun i => (n i,p i,l i)) (fun i => lane (n i) (p i) (l i)) T := by
  apply Paid.split (p := fun i => (p i).2.2) h Paid.input.snd.fst.snd.snd
  · exact Paid.input.snd.snd.congr (fun i => by rw [lane,ite_eq_left i.property])
  · let J := {i : I // (p i).2.2 ≠ true}
    let s := fun i : J => (n i,p i,l i)
    have u : Budget (fun i : J => T i) := fun i => h i
    have le : ∀ i : J, ((n i : ℕ):ℝ) ≤ T i := fun i => by
      have e := lim i
      rw [lane,ite_eq_right i.property] at e
      exact e
    have a := Fixed.var (F := F) (X := ℕ × Pin × Ids)
    exact ((a.fst.paid s u).pair (a.fst.payTab (.num 0) Fixed.right s u le)).congr
      (fun i => by rw [lane,ite_eq_right i.property];rfl)

theorem paid_repaint (g : I → Guidebook) (u : I → ChartData F) (b : I → ForestData)
    (p : I → Pin) (v : I → ℕ) (h : Budget T) (fee : Budget U)
    (lim : ∀ i, ((g i).2.1:ℝ) ≤ U i)
    (vol : ∀ i, (((lane (widthOf (g i)) (p i) (u i).2.2).1:ℝ)+1)*U i ≤ T i) :
    Paid F (fun i => (g i,u i,b i,p i,v i))
      (fun i => repaint (g i) (u i) (b i) (p i) (v i)) T := by
  let raw := fun i => (g i,u i,b i,p i,v i)
  let l := fun i => lane (widthOf (g i)) (p i) (u i).2.2
  have z := Paid.input (F := F) (a := raw) (T := T)
  have a := z.snd.fst
  have q := z.snd.snd.snd.fst
  have names := z.fst.snd.fst.pair z.snd.snd.fst.fst
  have n := z.fst.thenFixed (fixed_widthOf Fixed.var) h
  have hi : ∀ i, ((l i).1:ℝ) ≤ T i := fun i =>
    le_trans (le_add_of_nonneg_right zero_le_one)
      ((le_mul_of_one_le_right (by positivity) (fee i)).trans (vol i))
  have scan := (n.pair (q.pair a.snd.snd)).seq (paid_lane _ _ _ h hi)
  have m := (names.pair (q.pair (z.snd.snd.snd.snd.pair (a.snd.fst.pair scan)))).seq
    (paid_print _ _ _ _ l h fee lim vol)
  have t := Fixed.var (F := F) (X := Pin × Ids)
  have next := (q.pair a.snd.snd).thenFixed
    (t.fst.snd.snd.branch t.snd (Tape.fixed_push t.snd t.fst.snd.fst.fst)) h
  have note := ((q.pair z.snd.snd.snd.snd).pair a.fst.snd).thenFixed fixed_logPin h
  exact ((a.fst.fst.thenFixed (Fixed.var.inc (.num 1)) h).pair note).pair (m.pair next)

/-! Sufficient bounds for a combined change of forest, lane and grid. -/
section
variable {u : I → Frame F} {x y z : I → ℕ} {a : I → X}

def limit (u : Frame F) := u.1.2.1

def scans (u : Frame F) (x : ℕ) :=
  if baseAt u.1 x then (chart u).2.2.1 else widthOf u.1

omit [Field F] [DecidableEq F] in
theorem lane_len (u : Frame F) (x y : ℕ) :
    (lane (widthOf u.1) (makePin u.1 (chart u).1.1 x y) (chart u).2.2).1 = scans u x := by
  change (if baseAt u.1 x then (chart u).2.2 else allNames (widthOf u.1)).1 = scans u x
  unfold scans
  split <;> rfl

theorem paid_addBud {l : I → Ids} (v : Paid F a u T)
    (i : Paid F a x T) (j : Paid F a y T) (k : Paid F a z T)
    (p : Paid F a l T) (h : Budget T) (pos : ∀ t, 1 ≤ limit (u t))
    (link : ∀ t, (((l t).1:ℝ)+2)*limit (u t) ≤ T t)
    (size : ∀ t, ((scans (u t) (x t):ℝ)+1)*limit (u t) ≤ T t) :
    Paid F a (fun t => addBud (u t) (x t) (y t) (z t) (l t)) T := by
  have b := v.snd.snd.fst
  have pin := (v.fst.pair (b.fst.fst.pair (i.pair j))).thenFixed
    (fixed_makePin Fixed.left Fixed.right.fst Fixed.right.snd.fst Fixed.right.snd.snd) h
  have idx := v.thenFixed (fixed_index Fixed.var) h
  have e := paid_bindFresh idx pin.snd.fst.fst pin.snd.fst.snd i p h pos link
  have fee : Budget (fun t => (limit (u t):ℝ)) := fun t => by
    dsimp only; exact_mod_cast pos t
  have raw := v.fst.pair (b.pair (e.pair (pin.pair k)))
  exact (raw.seq (paid_repaint _ _ _ _ _ h fee (fun _ => le_rfl)
    (by intro t; have z := size t;rw [← lane_len _ _ (y t)] at z;exact z))).pair e

theorem paid_drawLine (u : I → Frame F) (x y : I → ℕ) (b : I → Bool) (h : Budget T)
    (pos : ∀ t, 1 ≤ limit (u t))
    (small : ∀ t, 4*(limit (u t):ℝ) ≤ T t)
    (size : ∀ t, ((scans (u t) (x t):ℝ)+1)*limit (u t) ≤ T t) :
    Paid F (fun t => (u t,x t,y t,b t)) (fun t => drawLine (u t) (x t) (y t) (b t)) T := by
  let z := fun t => mateAt (u t).1 (y t)
  let l := fun t => pairTape (y t) (z t)
  have w := Paid.input (F := F) (a := fun t => (u t,x t,y t,b t)) (T := T)
  have v := w.fst
  have i := w.snd.fst
  have j := w.snd.snd.fst
  have k := (v.fst.pair j).thenFixed (fixed_mateAt Fixed.left Fixed.right) h
  have p := (j.pair k).thenFixed (fixed_pairTape Fixed.left Fixed.right) h
  have big := paid_addBud v i j k p h pos
    (by intro t;change (((2:ℕ):ℝ)+2)*_ ≤ _;norm_num;exact small t) size
  have bind := paid_bindTo (v.thenFixed (fixed_index Fixed.var) h) j i p h pos
    (by intro t;change ((2:ℕ):ℝ)*(limit (u t):ℝ) ≤ T t;push_cast;linarith [small t,
      Nat.cast_nonneg (α := ℝ) (limit (u t))])
  have low := v.snd.snd.fst.pair bind
  have pick := Paid.choose (b := fun t => addBud (u t) (x t) (y t) (z t) (l t))
    (d := fun t => (chart (u t),bindTo (index (u t)) (y t) (x t) (l t))) h w.snd.snd.snd
    (big.pull Subtype.val) (low.pull Subtype.val)
  have flags := (v.snd.fst.pair (j.pair k)).thenFixed
    (fixed_clearLine Fixed.left Fixed.right.fst Fixed.right.snd) h
  have seats := (v.snd.snd.snd.snd.pair (i.pair (j.pair k))).thenFixed
    (fixed_recordGrow Fixed.left Fixed.right.fst Fixed.right.snd.fst Fixed.right.snd.snd) h
  exact v.fst.pair (flags.pair (pick.fst.pair (pick.snd.pair seats)))

end

end NR53.Ordinary.HI
