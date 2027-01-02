import NR15.Loom.Cab

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Loom

open NR53 NR53.Front NR15.Rake Finset
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {X V : Type} {T : ι → ℝ}
  {i j k l n m h r t : ℕ} {a : Desk F} {x : Front.Data F}
  {y : Drive F} {z : MapData F} {f : Mem ℕ}

def faces (m : Mid F) :=
  tab 0 m.1.1.1.1.1.1 (fromPin m.1.1.1.1 m.2)

def profile (m : Mid F) : Front.Data F :=
  let x := m.1.1.1.1
  (x.1,faces m,x.2.2)

theorem fix_profile : Fixed F (fun y : Mid F × Mem ℕ =>
    ((y.1.1.1.1.1.1,y.2,y.1.1.1.1.1.2.2) : Front.Data F)) := by circuit

theorem pay_undo (m : ι → Mid F)
    (z : ∀ i, Limit (restoreAll (m i)).1.1.1.1 (T i))
    (q : ∀ i, clean (restoreAll (m i)).1.1.1.1) :
    Paid F m (fun i => (restoreAll (m i)).1.1.1.1.2.2.1) T := by
  have b : Budget T := fun i => (z i).one
  have u := Fixed.var (F := F) (X := Mid F)
  have v := Fixed.var (F := F) (X := Mid F × ℕ)
  have g := v.fst.fst.fst.fst.fst
  have e : Paid F m (fun i => faces (m i)) T :=
    u.fst.fst.fst.fst.fst.fst.payTab (.num 0) (fromPin_cost g v.fst.snd v.snd)
      m b (fun i => (z i).total)
  have p := Paid.input.pair e
  have t := Fixed.var (F:=F) (X:=((Mid F × Mem ℕ) × ℕ) × ℕ)
  have l := t.fst.fst.fst
  have w := undoAt_cost l.fst.fst.fst.fst l.snd t.fst.snd t.snd
  have r : ∀ i, Limit (profile (m i)) (T i) :=
    fun i => ⟨(z i).width,(z i).named,(z i).price⟩
  have y : ∀ i, rare (profile (m i)) (undoAt (m i).1.1.1.1 (m i).2) := by
    intro i j h k a d
    have w := q i j h k a d
    change rectangle (m i).1.1.1.1.1.2 (m i).1.1.1.1.1.1
      (undoAt (m i).1.1.1.1 (m i).2) j k = 0 at w
    exact (rectangle_in (undoAt (m i).1.1.1.1 (m i).2) h a).symm.trans w
  exact p.seq (pay_grid fix_profile w r y)


end NR15.Loom
