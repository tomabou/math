import NR53.TightSheet

/-! Variant of NR53.TightOutput and NR53.TightSheet with a
local-to-global wire directory. The numerical readers are unchanged. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Sector
open NR53 Matrix Finset Skew Phys Phase
open Phys.Roll hiding Addr cell Format
abbrev Slots (F : Type) := ℕ × Mem ℕ × Bands.Level.Print.File F
variable {F : Type} [Field F] [DecidableEq F] {n : ℕ}
variable {V : Type} {r p : ℕ} {A : Mat F r p} {w : Fin p → ℤ} {J : Selection p}
    {f : Slots F} {Z : Table F p f.1 V} {loc : V → Roll.Addr}

def endAt (f : Slots F) (i : ℕ) (b : Bool) := Bands.Level.Print.arm f.2.2 (f.2.1 i) b

abbrev Format (F : Type) := (ℕ × ℕ) × (Mem ℕ × Mem ℕ) × Slots F

def atRow (r : ℕ) (m : Mem ℕ × Mem ℕ) (f : Slots F) (i : ℕ) : Roll.Addr :=
  if i < r then ordinary (m.2 i) else
  if i < r+f.1 then endAt f (i-r) false else endAt f (i-(r+f.1)) true

def atCol (p : ℕ) (m : Mem ℕ × Mem ℕ) (f : Slots F) (k : ℕ) : Roll.Addr :=
  if k/2 < p then ordinary (m.2 (axisId m.1 k)) else endAt f (k/2-p) true
def cell (r p : ℕ) (m : Mem ℕ) (f : Slots F) (i k : ℕ) (v : F) : F :=
  let q := if i < r+f.1 then v else 0
  if k/2 < p then if axisId m k < r then unit F i (axisId m k) else q
  else if k%2 = 1 then unit F i (r+f.1+(k/2-p)) else q

def emit (r p : ℕ) (m : Mem ℕ × Mem ℕ) (f : Slots F) (i k : ℕ) : F :=
  cell r p m.1 f i k (Bands.Level.Print.value f.2.2 (atRow r m f i) (atCol p m f k))

def tableOut (r p : ℕ) (m : Mem ℕ × Mem ℕ) (f : Slots F) : Grid F :=
  rectangle (r+f.1+f.1) (2*(p+f.1)) (emit r p m f)

def treeOut (r : ℕ) (m : Mem ℕ × Mem ℕ) (f : Slots F) : TreeData :=
  let d := r+f.1+f.1
  (f.1,tab 0 d (fun i => -Bands.Level.Print.fee f.2.2 (atRow r m f i)),
    tab (fun _ => false) f.1 (fun e => tab false d (fun i => Bands.Level.Print.member f.2.2 (f.2.1 e) (atRow r m f i))),
    tab 0 f.1 (fun e => Bands.Level.Print.len f.2.2 (f.2.1 e)))

def realize (x : Format F) : NR53.Bundle F :=
  ((x.1.1,x.1.2,x.2.2.1),tableOut x.1.1 x.1.2 x.2.1 x.2.2,treeOut x.1.1 x.2.1 x.2.2)

structure Reads (m : Mem ℕ × Mem ℕ) (f : Slots F) (Z : Table F p f.1 V) (loc : V → Roll.Addr)
    (a : Fin p × Bool ≃ Fin n) : Prop where
  real : ∀ i, loc (Z.names.first i) = ordinary (m.2 (a i).val)
  aux : ∀ e b, loc (Z.names.extra e b) = endAt f e.val b
  toll : ∀ i, Bands.Level.Print.fee f.2.2 (loc i) = Z.fee i
  size : ∀ e : Fin f.1, Bands.Level.Print.len f.2.2 (f.2.1 e.val) = Z.cuts.len e
  part : ∀ e : Fin f.1, ∀ i, Bands.Level.Print.member f.2.2 (f.2.1 e.val) (loc i) = true ↔ i ∈ Z.cuts.part e
  data : ∀ i k, Bands.Level.Print.value f.2.2 (loc i) (loc k) = Z.mat i k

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

end NR15.Tier.Sector
