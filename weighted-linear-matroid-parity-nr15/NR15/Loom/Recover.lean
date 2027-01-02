import NR15.Loom.Profile
import NR53.StackPop
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Loom

open NR53 NR53.Front NR15.Rake Finset
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {X V : Type} {T : ι → ℝ}
  {i j k l n m h r t : ℕ} {a : Desk F} {x : Front.Data F}
  {y : Drive F} {z : MapData F} {f : Mem ℕ}

theorem pay_restore (m : ι → Mid F)
    (z : ∀ i, LimitAt (restoreAll (m i)).1 (T i))
    (d : ∀ i, clean (restoreAll (m i)).1.1.1.1) :
    Paid F m (fun i => restoreAll (m i)) T := by
  have a : Budget T := fun i => (z i).bound.one
  have u := Fixed.var (F := F) (X := Mid F)
  have v := Fixed.var (F := F) (X := Mid F × ℕ)
  have q := Fixed.var (F := F) (X := (Mid F × ℕ) × ℕ)
  have k := u.fst.fst.fst.fst.fst
  have f := v.fst.fst.fst.fst.fst
  have g := q.fst.fst.fst.fst.fst.fst
  have l (i) := (z i).bound.total
  have e := k.fst.payTab (.num 0) (fromPin_cost f v.fst.snd v.snd) m a l
  have h := k.fst.payTab (.lit 0) (undoRow_cost f v.fst.snd f.snd.snd.snd v.snd) m a l
  have r := k.fst.payTab blank_cost (pop_cost v.fst.snd v.snd) m a l
  have c := pay_undo m (fun i => (z i).bound) d
  have t := u.fst.snd.fst.payRect k.fst (undoRow_cost g q.fst.fst.snd
    (q.fst.fst.fst.snd.snd.get q.fst.snd) q.snd) m a
      (fun i => ⟨(z i).depth,l i,(z i).work⟩)
  have y := (k.paid m a).pair (e.pair (c.pair h))
  have p := (u.fst.paid m a)
  exact (((y.pair p.fst.fst.snd).pair p.fst.snd).pair (p.snd.fst.pair t)).pair r

theorem pay_active (s : ι → Cabinet F)
    (z : ∀ i, LimitAt (s i).1 (T i))
    (d : ∀ i, clean (s i).1.1.1.1)
    (p : ∀ i, Scan.Sound (litData (armed (s i))))
    (z' : ∀ i, LimitAt (hopBack (s i)).1 (T i))
    (d' : ∀ i, clean (hopBack (s i)).1.1.1.1) :
    Paid F s (fun i => hopBack (s i)) T :=
  (pay_climb s z d p).seq (pay_restore _ z' d')


end NR15.Loom
