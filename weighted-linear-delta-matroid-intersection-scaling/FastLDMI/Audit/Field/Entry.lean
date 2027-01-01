import FastLDMI.Audit.Field.Reach
import FastLDMI.MM.PivotRun

/-! Header inventories for a rectangular elimination and a principal
pivot, including the regularity test. -/
namespace FastLDMI.Audit.FieldCheck
open MM MM.Schur

variable {F A B : Type} [Field F] [DecidableEq F] {D : ℕ → Prop} {m n h : ℕ}

theorem ready.annotate (u : D m) :
    ready D (Schur.annotate (F := F) (m := m) (n := n)) :=
  fst.pair (snd.pair (snd.left.pipe (tally u)))

theorem ready.describe (l : D m) (r : D n) (f : D (width h))
    (hm : m ≤ width h) (hn : n ≤ width h) :
    ready D (Schur.describe (F := F) hm hn) := by
  let z := width_pos h
  exact (snd.pair (((fst.multiply snd z hm hm hn f l l r).pipe (diagonal l)).pair
    ((snd.multiply fst z hn hn hm f r r l).pipe (diagonal r)))).pipe (annotate l)

theorem report_ok {d : Frame h} (a : ∀ i, has d i → D i) (l : D m) (r : D n)
    (hm : m ≤ width h) (hn : n ≤ width h) :
    ready D (report (F := F) h hm hn) :=
  (ready.snd.pair (solution_ok a l r)).pipe (ready.describe l r (frame a) hm hn)

theorem ready.mix (u : D m) (flip : Bool) : ready D (mixRows (F := F) (m := m) flip) := by
  cases flip <;> refine ⟨rfl,u,rfl,u,rfl,?_⟩
  all_goals repeat' first | rfl | constructor

theorem ready.conclude (l : D m) (f : D (width h)) (hm : m ≤ width h) :
    ready D (Schur.conclude (F := F) hm) := by
  let z := width_pos h
  exact (((snd.multiply fst.left z hm hm hm f l l l).pipe (diagonal l)).pipe (all l)).pair
    (fst.right.multiply snd z hm hm hm f l l l)

theorem pivot_ok {d : Frame h} (a : ∀ i, has d i → D i) (l : D m)
    (hm : m ≤ width h) :
    ready D (pivotEntry (F := F) h hm hm) := by
  have g := ((ready.fst (F := F) (B := Sq F m × Sq F m)).pair ready.snd.left).pipe
    (solution_ok a l l)
  exact (ready.fst.pair
    (ready.snd.pipe ((ready.mix l false).pair (ready.mix l true)))).pipe
      ((ready.snd.pair g).pipe (ready.conclude l (frame a) hm))

end FastLDMI.Audit.FieldCheck
