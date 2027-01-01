import FastLDMI.Audit.Field.Phase

/-! All recursive depths are reached along the actual frame chain. -/
namespace FastLDMI.Audit.FieldCheck
open MM MM.Schur

variable {F : Type} [Field F] [DecidableEq F] {D : ℕ → Prop} {h m n : ℕ}

theorem last (d : D 1) : ready D (leaf (F := F)) := by
  refine ⟨rfl,d,rfl,d,rfl,?_⟩
  repeat' first | rfl | constructor

theorem frame {d : Frame h} (a : ∀ i, has d i → D i) : D (width h) :=
  a _ (by rw [width_eq]; exact FieldCheck.rows d)

theorem reachable (d : Frame h) (a : ∀ i, has d i → D i) :
    ready D (recursive (F := F) h) := by
  induction h with
  | zero =>
    rw [recursive]
    exact last (frame a)
  | succ h ih =>
    have b : ∀ i, has d.parent i → D i := fun _ x => a _ (older d x)
    have u := ih d.parent b
    have f := frame a
    have p := frame b
    rw [recursive]
    exact step p f u true true (step p f u true false
      (step p f u false true (step p f u false false (ready.zeros f))))

theorem solution_ok {d : Frame h} (a : ∀ i, has d i → D i) (l : D m) (r : D n) :
    ready D (solution (F := F) m n h) := by
  have f := frame a
  exact ((ready.fst.pair (ready.snd.pipe (ready.resize l r f f))).pipe (reachable d a)).pipe
    (ready.resize f f r l)

end FastLDMI.Audit.FieldCheck
