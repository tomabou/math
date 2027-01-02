import NR15.Tide.Send

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tide

open NR53 NR53.Front NR15.Rake NR15.Loom Finset
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {X V : Type} {T : ι → ℝ}
  {i j k l n m h r t : ℕ} {a : Desk F} {x : Front.Data F}
  {y : Drive F} {z : MapData F} {f : Mem Bool} {K : ι → Mem Bool}
  {v : ℝ} {s : Cabinet F}

theorem pay_undo (m : ι → Mid F)
    (z : ∀ i, Islet.Allowed (restoreAll (m i)).1.1.1.1 (K i) (T i))
    (q : ∀ i, clear (restoreAll (m i)).1.1.1.1 (K i)) :
    Paid F (fun i => (m i,K i)) (fun i => (restoreAll (m i)).1.1.1.1.2.2.1) T := by
  have b : Budget T := fun i => (z i).one
  have u := Fixed.var (F := F) (X := Mid F)
  have v := Fixed.var (F := F) (X := Mid F × ℕ)
  have g := v.fst.fst.fst.fst.fst
  have e : Paid F m (fun i => faces (m i)) T :=
    u.fst.fst.fst.fst.fst.fst.payTab (.num 0) (fromPin_cost g v.fst.snd v.snd)
      m b (fun i => (z i).total)
  have p := (Paid.input.pair e)
  have t := Fixed.var (F:=F) (X:=((Mid F × Mem ℕ) × ℕ) × ℕ)
  have l := t.fst.fst.fst
  have w := undoAt_cost l.fst.fst.fst.fst l.snd t.fst.snd t.snd
  have r : ∀ i, Islet.Allowed (profile (m i)) (K i) (T i) :=
    fun i => ⟨⟨(z i).width,(z i).labels,(z i).keep⟩,(z i).due⟩
  have y : ∀ i, rare (page (profile (m i)) (K i)) (undoAt (m i).1.1.1.1 (m i).2) := by
    intro i j h k a d
    have w := q i j h k a d
    change rectangle (m i).1.1.1.1.1.2 (m i).1.1.1.1.1.1
      (undoAt (m i).1.1.1.1 (m i).2) j k = 0 at w
    exact (rectangle_in (undoAt (m i).1.1.1.1 (m i).2) h a).symm.trans w
  exact ((Paid.input.fst.seq p).pair Paid.input.snd).seq (grid fix_profile w r y)

end NR15.Tide
