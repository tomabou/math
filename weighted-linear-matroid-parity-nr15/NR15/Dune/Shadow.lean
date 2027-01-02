import NR15.Dune.Outside

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Dune

open NR53 NR53.Front Skew Skew.Hubs Wedge Phys
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle
open NR15.Tide
variable {F : Type} [Field F] [DecidableEq F] {n k l m : ℕ}
  {U H Y : Type} [Fintype U] [Fintype H] {B : Family F (Fin n) U} {A : Hubs B H}
  {P : H → FamilyOut F (Fin n)} {q : Fin n → Y}
  {z z' : Cabinet F} {f : Mem Bool} {i j : Fin n} {w : Look A z P}
  {ι : Type*} {T : ι → ℝ}
namespace Placed
variable (u : Placed q f z A P)
include u


theorem lit : InputOK (startHubs A (armed z)) (litData (armed z)) := u.stacked.root.lit

theorem closed : Islet.Closed (litData (armed z)) f := by
  refine ⟨Scan.sound u.lit,fun i p => u.group p,?_,?_⟩
  · intro k h b
    let i : Fin n := ⟨k,h.trans_eq u.length⟩
    have w : B.c i = 0 := (u.stacked.root.data.input i).symm.trans (u.source i b)
    have e : (litData (armed z)).2.2.2 k = eqRow B (armed z) i := u.lit.input i
    rw [e]
    simp [eqRow,w]
  intro k h b l r
  let i : Fin n := ⟨k,h.trans_eq u.length⟩
  let j : Fin n := ⟨l,r.trans_eq u.length⟩
  have e : edge (litData (armed z)) k l = (trimmed B (armed z).1.2).B i j :=
    u.lit.mat i j
  rw [e,trim_at]
  simp [u.zero (i:=i) (j:=j) (.inl b)]

theorem old (p : k < (printed z).1.1) (b : f k = false) :
    Front.lookup (contact z).1 (contact z).2 k = zeroCard ((printed z).2.1 k) := by
  let x := litData (armed z)
  let t := steer x
  have a : Front.lookup x (scanAll x) k = zeroCard (x.2.1 k) := u.closed.cold p b
  have e : wideAt t (x.2.1 k) = false := by
    simp only [wideAt,t,steer,Front.lookup] at *
    rw [(u.closed.sound.names k p).2,a]
    rfl
  have r : rateAt t (x.2.1 k) = 0 := by
    simp only [rateAt,t,steer,Front.lookup] at *
    rw [(u.closed.sound.names k p).2,a]
    rfl
  change Front.lookup (reselect t).1 (reselect t).2 k = zeroCard (x.2.1 k)
  change tab (zeroCard 0) x.1.1 (pinCard t (votes t)) (x.2.1 k) = _
  rw [tab_in _ _ (u.closed.sound.names k p).1,pinCard]
  unfold x at e r ⊢
  simp [e,r,zeroCard]

theorem waits (p : k < (printed z).1.1) (b : f k = false) :
    wideAt (contact z) k = false ∧ rateAt (contact z) k = 0 ∧
    factorAt (contact z) k = 0 := by
  simp [wideAt,rateAt,factorAt,u.old p b,zeroCard]

end Placed


end NR15.Dune
