import NR15.Tide.Undo

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tide

open NR53 NR53.Front NR15.Rake NR15.Loom Finset
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {X V : Type} {T : ι → ℝ}
  {i j k l n m h r t : ℕ} {a : Desk F} {x : Front.Data F}
  {y : Drive F} {z : MapData F} {f : Mem Bool} {K : ι → Mem Bool}
  {v : ℝ} {s : Cabinet F}

theorem pay_restore (m : ι → Mid F)
    (z : ∀ i, Costs (restoreAll (m i)).1 (K i) (T i))
    (d : ∀ i, clear (restoreAll (m i)).1.1.1.1 (K i)) :
    Paid F (fun i => (m i,K i)) (fun i => restoreAll (m i)) T := by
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
  have c := Tide.pay_undo m (fun i => (z i).bound) d
  have t := u.fst.snd.fst.payRect k.fst (undoRow_cost g q.fst.fst.snd
    (q.fst.fst.fst.snd.snd.get q.fst.snd) q.snd) m a
      (fun i => ⟨(z i).depth,l i,(z i).work⟩)
  have y := Paid.input (F:=F) (T:=T) (a:=fun i => (m i,K i))
  have p := (u.fst.paid m a)
  have s := (y.fst.seq (k.paid m a)).pair ((y.fst.seq e).pair (c.pair (y.fst.seq h)))
  have d := y.fst.seq p
  exact (((s.pair d.fst.fst.snd).pair d.fst.snd).pair (d.snd.fst.pair (y.fst.seq t))).pair (y.fst.seq r)

end NR15.Tide
