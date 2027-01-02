import NR53.TightOutput
import NR53.PrintCuts
import NR53.TerminalInterior
import NR53.TerminalTrial

/-! The converted row and column addresses give the compact paired matrix and its dual arrays. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Tight
open Matrix Finset Skew Phys Phase
open Phys.Roll hiding Addr cell Format
variable {F : Type} [Field F] [DecidableEq F] {n : ℕ}
variable {V : Type} {r p : ℕ} {A : Mat F r p} {w : Fin p → ℤ} {J : Selection p}
    {f : Bands.Level.Print.File F} {Z : Table F p f.1 V} {loc : V → Roll.Addr}

section
variable {m : Mem ℕ × Mem ℕ} {a : Fin p × Bool ≃ Fin n} {g : ↥J × Bool ≃ Fin r}
namespace Reads
variable (h : Reads m f Z loc a) (b : Lines g a)

include h b

theorem row (i : Fin (r+f.1+f.1)) : atRow r m f i.val = loc (Z.atRow g i) := by
  obtain ⟨⟨i,t⟩|⟨e,(_|_)⟩,rfl⟩ := (arrange g f.1).surjective i
  all_goals rw [Table.row_at]
  · change atRow r m f (g (i,t)).val = loc (Z.names.first (i.val,t))
    rw [atRow,ite_eq_left (g (i,t)).isLt,b,h.real]
  · change atRow r m f (r+e.val) = loc (Z.names.extra e false)
    rw [h.aux]
    simp [atRow,e.isLt]
  change atRow r m f (r+f.1+e.val) = loc (Z.names.extra e true)
  rw [h.aux]
  simp [atRow,show ¬r+f.1+e.val < r by omega]

theorem dual : readTree (r+f.1+f.1) (treeOut r m f) = Z.dual g := by
  classical
  have t (i : Fin (r+f.1+f.1)) : (treeOut r m f).2.1 i.val = -Z.fee (Z.atRow g i) := by
    simp [treeOut,h.row b,h.toll]
  have l (e : Fin f.1) : (treeOut r m f).2.2.2 e.val = Z.cuts.len e := by
    simp [treeOut,h.size]
  have s (e : Fin f.1) : univ.filter (fun i : Fin (r+f.1+f.1) =>
      (treeOut r m f).2.2.1 e.val i.val) = univ.filter (fun i => Z.atRow g i ∈ Z.cuts.part e) := by
    ext i
    simp [treeOut,h.row b,h.part]
  unfold readTree
  congr 1
  · exact funext t
  · exact funext s
  · exact funext l

variable (q : Order J r m.1 a)

include q in
theorem original (i : Fin (r+f.1+f.1)) (j : Fin p) (u : Bool) :
    emit r p m f i.val (2*j.val+leg u) = (Z.matrix g).col (Fin.castAdd f.1 j,u) i := by
  obtain ⟨t,w⟩ := at_leg j.val u
  simp only [emit,cell,atCol,axisId,t,w,ite_eq_left j.isLt,q.ids]
  by_cases c : j ∈ J
  · rw [ite_eq_left ((q.front j u).mpr c),Table.basis_col (Z := Z) (g := g) ⟨j,c⟩]
    rw [← b ⟨j,c⟩ u]
    exact ident _ i (arrange g f.1 (.inl (⟨j,c⟩,u)))
  rw [ite_eq_right (mt ((q.front j u).mp) c),Table.empty_col j c,
    h.row b,← h.real (j,u),h.data]
  rfl

theorem artificial (i : Fin (r+f.1+f.1)) (e : Fin f.1) (u : Bool) :
    emit r p m f i.val (2*(p+e.val)+leg u) = (Z.matrix g).col (Fin.natAdd p e,u) i := by
  obtain ⟨t,w⟩ := at_leg (p+e.val) u
  simp only [emit,cell,atCol,t,w,ite_eq_right (show ¬p+e.val < p by omega),Nat.add_sub_cancel_left]
  cases u with
  | false =>
    rw [Table.forced_col,h.row b,← h.aux e true,h.data]
    rfl
  | true =>
    rw [Table.last_col]
    exact ident _ i (Fin.natAdd (r+f.1) e)

include q in
theorem matrix : asMat (r+f.1+f.1) (p+f.1) (tableOut r p m f) = Z.matrix g := by
  ext i ⟨j,u⟩
  have v : 2*j.val+leg u < 2*(p+f.1) := by
    have := j.isLt
    unfold leg; split <;> omega
  simp only [asMat,of_apply,tableOut,rectangle,tab,ite_eq_left i.isLt,ite_eq_left v]
  obtain ⟨j|e,rfl⟩ := finSumFinEquiv.surjective j
  · exact h.original b q i j u
  exact h.artificial b i e u

end Reads
end

/-! Build a sheet on the original columns from the short directory. Neither the choice of the matching witness nor the inverse name map is used by the program. -/
section
open Phys.Bands.Level.Print hiding File arm
variable {P : Input F} {y : Mem Bool} {v : Branched.Addr}
  {z : Depot F} {h : ℕ} {D : Mat F (P.rows+h+h) (P.pairs+h)}
  {w₀ : Fin P.pairs → ℤ} {a₀ : Fin (P.pairs+h) × Bool ≃ Fin n}

def prepare (P : Input F) (y : Mem Bool) (v : Branched.Addr) (z : Depot F) : Format F :=
  let m := Roll.labels P y
  (P.1,(m,Terminal.translate P.pairs m v),file (Branched.start z 0))

def toBundle (P : Input F) (y : Mem Bool) (v : Branched.Addr) (z : Depot F) :=
  realize (prepare P y v z)

end

end NR53.Branched.Tight
