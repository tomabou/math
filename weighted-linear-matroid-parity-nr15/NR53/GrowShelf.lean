import NR53.ArmOutput

/-! The two grow cases need exactly the same slot write. Dummy
vertices in the immediate case disappear in the projected strand. -/
set_option autoImplicit false
namespace NR53.Ordinary.HI
open Finset UMP.HI UMP.HI.Config
variable {V F : Type} [DecidableEq V] [Fintype V] [Field F] [DecidableEq F]
  {s : UMP.HI.State V F} {c : Config V}
  {x y u v z : V} {p q : List V} {f : UMP.HI.Fork V} {k : ℕ}

variable {e : V → ℕ} {a : ArmIndex} {j : ℕ} {t : UMP.HI.State V F}

variable {w : Shelves}

def recordGrow (w : Shelves) (x y z : ℕ) :=
  saveSlot w z (joinEnd (w.2.2 x) y z)

theorem grow_path (ok : c.ChartSource s) (sp : c.Space s) (v : c.Virgin s y)
    (l : s.labeled z = true) (x : V) :
    ((c.prepare s x y).pivot (c.make s x y (c.pair y))).path z = s.path z := by
  let d := c.make s x y (c.pair y)
  have old : d.old z := sp.old (.inl l)
  have empty : (s.path z).any d.inside ≠ true := by
    intro h
    obtain ⟨i,hi,m⟩ := List.any_eq_true.mp h
    have seen := ok.2.2.1.tracked.table.paths z i hi
    have oi : d.old i := sp.old seen.symm
    have pair : c.pair y i = true := (make_old oi).symm.trans m
    simp only [UMP.HI.Config.pair,Bool.or_eq_true,beq_iff_eq] at pair
    obtain ⟨a,b⟩ := v.fresh _ pair
    simp [a,b] at seen
  change (c.prepare s x y).liftPath d z = _
  rw [UMP.HI.State.liftPath,ite_eq_right old.2]
  exact ite_eq_right empty

theorem grow_written (ok : c.ChartSource s) (sp : c.Space s) (v : c.Virgin s y)
    (ry : c.real y = true) (rz : c.real (c.mate y) = true)
    (inj : Function.Injective e) (old : Housed e c s w) (m : s.Listed x) (k : ℕ) (flag : Bool) :
    Housed e c (c.discover s k x y flag) (recordGrow w (e x) (e y) (e (c.mate y))) := by
  let t := c.discover s k x y flag
  let d := c.make s x y (c.pair y)
  let g := fun i => strand e c (t.path i)
  have live := nonempty_path ok.2.2.1.walks (listed_label ok m).1
  have un := (v.fresh _ (.inr rfl)).2
  have prior : Contains e s.vl g w := by
    apply Contains.relate old
    intro j i h
    have l := (ok.1.1.places.slots j i h).1
    have miss : i ≠ c.mate y := fun e => Bool.noConfusion (un.symm.trans (e ▸ l))
    have diff : i ≠ y := fun e => Bool.noConfusion ((v.fresh y (.inl rfl)).2.symm.trans (e ▸ l))
    have eq : t.path i = s.path i := by
      unfold t
      cases flag
      · simp [discover,lower,miss,UMP.HI.Config.prepare]
      · simp [discover,instant,UMP.HI.State.join,lower,miss,diff,grow_path ok sp v l]
    exact congrArg (strand e c) eq.symm
  have new : g (c.mate y) = joinEnd (w.2.2 (e x)) (e y) (e (c.mate y)) := by
    rw [old.str m]
    unfold g t
    cases flag
    · simp [discover,lower,strand_grow e live ry rz]
    · have nn : s.path x ++ [d.bud,d.tip] ≠ [] := by simp
      simp only [discover,ite_true,instant,UMP.HI.State.join,lower]
      rw [strand_grow e nn ry rz,strand_tip (x := d.bud) (y := d.tip) e live (sp.dummy _) (sp.dummy _)]
  have post : t.vl = s.vl.push [c.mate y] (c.height t) := by
    unfold t
    cases flag <;> rfl
  unfold Housed recordGrow
  rw [← new]
  change Contains e t.vl g _
  rw [post]
  exact prior.push inj (fun j h => new_label ok un ⟨j,h⟩) rfl

end NR53.Ordinary.HI
