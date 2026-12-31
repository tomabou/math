import NR53.ArmOutput

/-! At a fresh joint the pivot, ordering and strand writes all use
the same first high entrance as the retiring name. -/
set_option autoImplicit false
namespace NR53.Ordinary.HI
open Finset UMP.HI UMP.HI.Config
variable {V F : Type} [DecidableEq V] [Fintype V] [Field F] [DecidableEq F]
  {s : UMP.HI.State V F} {c : Config V}
  {x y u v z : V} {p q : List V} {f : UMP.HI.Fork V} {k : ℕ}

variable {e : V → ℕ} {a : ArmIndex} {j : ℕ} {t : UMP.HI.State V F}

variable {w : Shelves}

theorem drop_high (bank : c.Bank) (scan : c.MergeScan s k x y)
    (found : s.fork x y = some f) (m : c.NewArm s f z) (e : V → ℕ) :
    dropTag (armsOf e s f) = e z+1 := by
  obtain ⟨_,_,h,_⟩ := both_heads bank scan found m
  simp only [dropTag,armsOf,m.same,ite_true,head_id e h]

theorem inserted (bank : c.Bank) (scan : c.MergeScan s k x y)
    (found : s.fork x y = some f) (m : c.NewArm s f z)
    (g : Named e c s a) (act : s.Available) (ord : SlotOrder s) (quiet : s.Quiet)
    (old : Housed e c s w) :
    Housed e c (c.insertArm s k x y f (c.step s f z))
      (distribute a w (e x) (e y) (armsOf e s f)) := by
  have ok := scan.step.ready.good
  have r := (scan.found bank found).1
  have sp := bank.beforeChart.space s ok
  have q := pivot_keys bank scan found m g act ord quiet
  have now := old.pivot ok m.splice
  let t := s.pivot (c.step s f z)
  have live : ∀ i, t.Listed i → t.labeled i = true := by
    intro i l
    have h := (listed_label ok (show s.Listed i from l)).1
    simp [t,UMP.HI.State.pivot,h]
  simp only [distribute,drop_high bank scan found m e]
  simp only [give,armsOf,arrange_pivot bank scan found m g act ord quiet]
  change Housed e c (t.install c (t.batch c f) (t.armsPath f x y)
    (some (z,(c.step s f z).bud))) _
  apply now.install g.inj live _ _ q.retiring
  intro i hi
  rw [pivot_ready r sp z] at hi
  have h := in_entrances.mp hi
  obtain ⟨lx,ly,_⟩ := scan.contacts bank
  have fresh : (c.step s f z).old i :=
    ⟨spare_off r sp _ h.1 _,spare_off r sp _ h.1 _⟩
  have chosenLab : s.labeled (chosen f x y i) = true := by unfold chosen;split <;> assumption
  exact turn_exact bank scan found g act old now rfl (lift_live ok.2.2.1.walks m.splice lx)
    (lift_live ok.2.2.1.walks m.splice ly) hi (r.after m.splice m.same rfl h fresh chosenLab)

end NR53.Ordinary.HI
