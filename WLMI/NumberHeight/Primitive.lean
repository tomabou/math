import WLMI.NumberHeight.Inspect
import WLMI.ColorHeight.Rules

/-! # Scalar cases of the search expression estimate -/
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 4000
namespace WLMI.NumberHeight
open Height PivotBits Design WeightBits
open ThreadBits (Poly)
variable {K : Type} [Field K] [DecidableEq K] {g : Gauge K} {N a b i j k m : ℕ}
  {X Y Z : Ty} {s : Fin N → K} {w : Design.Name → ℕ} {h : 0 < N}
  {p : Expr X Y} {q : Expr Y Z}
set_option linter.unusedSectionVars false

theorem pay (e : g.loss ≤ i) {x : X.val K N} {o : Op X Y} (u : Fits g N i X x) :
    Fits g N (i+i+i+1) Y (o.eval x) := by
  have le : i ≤ i+i+i+1 := by omega
  have he : 2^i ≤ (2:ℕ)^(i+i+i+1) := Nat.pow_le_pow_right (by decide) le
  cases o with
  | zero => exact Nat.zero_le _
  | one => exact Nat.two_pow_pos _
  | add =>
    rw [Fits,Fits,Fits] at u
    refine (Nat.add_le_add u.1 u.2).trans ?_
    rw [← mul_two,← pow_succ]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  | sub => rw [Fits] at u; exact (Nat.sub_le _ _).trans (Nat.le_trans u.1 he)
  | div => rw [Fits] at u; exact (Nat.div_le_self _ _).trans (Nat.le_trans u.1 he)
  | mod => rw [Fits] at u; exact (Nat.mod_le _ _).trans (Nat.le_trans u.1 he)
  | mul =>
    rw [Fits,Fits,Fits] at u
    refine (Nat.mul_le_mul u.1 u.2).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  | kzero => exact Size.zero
  | kone => exact Size.one
  | kinv => exact (Size.inv u).mono le
  | kadd => rw [Fits] at u; exact (Size.add u.1 u.2).mono (by omega)
  | ksub => rw [Fits] at u; exact (Size.sub u.1 u.2).mono (by omega)
  | kmul => rw [Fits] at u; exact (Size.mul u.1 u.2).mono (by omega)
  | fst => rw [Fits] at u; exact u.1.mono le
  | snd => rw [Fits] at u; exact u.2.mono le
  | copy => exact u.mono le
  | _ => trivial

theorem atom_checked {x : X.val K N} {o : Op X Y} (c : ColorHeight.Basic o)
    (u : Fits g N i X x) : CheckOp g N i o x := by
  cases o with
  | times | recip => exact False.elim c
  | mul | kmul => rw [Fits] at u; exact u.1
  | kinv => exact u
  | _ => trivial

theorem Tame.atom {o : Op X Y} (c : ColorHeight.Basic o) : Tame (.atom o) := by
  refine ⟨_,((ThreadBits.Poly.id.add .id).add .id).add (.const 1),?_⟩
  intro K _ _ g N i s w h e x hx
  exact ⟨(atom_checked c hx).mono (by dsimp only; omega),pay e.loss hx⟩

theorem Tame.size : Tame (.size (X:=X)) :=
  ⟨_,.id,fun _ e _ _ => ⟨trivial,e.value le_rfl⟩⟩

theorem Tame.slot (a : Design.Name) : Tame (.slot (X:=X) a) :=
  ⟨_,.id,fun _ e _ _ => ⟨trivial,e.slot a⟩⟩

theorem Tame.alphabet : Tame (.alphabet (X:=X)) :=
  ⟨_,.id,fun _ e _ _ => ⟨trivial,e.seed⟩⟩

end WLMI.NumberHeight
