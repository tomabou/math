import NR15.Tier.SliceOwner
import NR15.Tier.SliceTable
import NR15.Tier.Cell
/-! Interpret the cropped matrices as a valid local view. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Deal
open NR53 NR53.Phys NR53.Skew Classical Matrix Finset NR53.Front
open NR53.Phys.Bands NR53.Phys.Bands.Level
open NR15.Tier.Wire.Reader (run Computed Source Shelved)
variable {F : Type} [Field F] [DecidableEq F] {x : Hand F} {n : ℕ}
  {X : Cabinet F} {ρ : Fin n → Fin n} {j : Fin n} {f : Axis x ↪ Fin n}
  {C Y : Matrix (Fin n) (Fin n) F} {u W : Fin n → Fin n → F}


def physicalAxis (x : Hand F) (f : Axis x ↪ Fin n) :=
  (number x).symm.toEmbedding.trans f

def ticket (x : Hand F) (M : Wire.GridOp.Rects F) : Wire.Partial.Request F :=
  ((rows x,(slots x).1,2*pairs x),((slots x).2,axes x),M)

def changeGrid (x : Hand F) (z : Grid F × Grid F) : Hand F :=
  (x.1,root x,addr x,charge x,file x,map x,z)
def reduced (x : Hand F) : Hand F :=
  changeGrid x (Wire.Partial.read (ticket x (Wire.Reader.prepare (file x)).2))

namespace Site
variable (a : Site x X ρ j f)
include a

theorem axis_ids : Wire.Partial.lists (physicalAxis x f) (axes x) := by
  intro i
  obtain ⟨i,rfl⟩ := (number x).surjective i
  rw [axes,tab_in _ _ (number x i).isLt,a.address]
  simp [physicalAxis]

theorem axis_row (i : Fin (2*pairs x)) :
    i.val < rows x ↔ (physicalAxis x f i).val < count X := by
  obtain ⟨⟨i,v⟩,rfl⟩ := (number x).surjective i
  rw [(order x).front i v,← a.side_iff (i,v),row_iff]
  simp [physicalAxis]

theorem slots_positive : 0 < (slots x).1 := by
  have y : (directory X).1 + 1 = (Deal.file x).1 :=
    (congrArg Prod.fst a.view.file).symm
  have m : owns x (directory X).1 = true := by
    rw [owns,y,decide_eq_true_eq.mpr rfl,Bool.true_or]
  obtain ⟨d,w,_⟩ := a.listed.all _ (Nat.lt_succ_self _) m
  exact Nat.zero_lt_of_lt w

variable {E V : Type} [Fintype E] [Fintype V] [DecidableEq V]
  {T : Board F (Fin n) E V} {D : Trail V} {g : E → Bands.Key n}
  {M : Matrix (Fin n) (Fin n) F → Matrix (Fin n) (Fin n) F}

theorem covered (s : Source X ρ C u) (c : Print.Effective X T D g ρ M) :
    Wire.Partial.Cover (Wire.Reader.prepare (Print.file X)).2 a.index (physicalAxis x f) := by
  obtain ⟨d,q,⟨e,l,t,b,w⟩⟩ := a.wires c
  have m : d = a.index.trans (Print.order e).toEmbedding := by
    ext i : 1
    exact (b i).trans (congrArg (Print.order e) (Fin.ext (w i).symm))
  subst d
  have si : Wire.Simple (Print.book X T) :=
    Wire.simple c.valid s.model.alt (inset c.trace) (inner c.trace)
  refine Wire.Partial.cover c ⟨?_,q.wire,q.shade⟩ t si
  intro k
  rw [← a.original k]
  refine ⟨fun ⟨i,v⟩ => ⟨(number x).symm i,v⟩,?_⟩
  rintro ⟨i,rfl⟩
  exact ⟨number x i,by simp [physicalAxis]⟩

theorem locate (b : Computed X ρ C u Y W) (c : Print.Effective X T D g ρ M)
    (i : Axis x) (v : (run X).2.1 (f i).val ≠ 0) :
    ∃ k, (run X).2.1 (f i).val - 1 = (a.index k).val := by
  obtain ⟨k,l,r,h⟩ := b.dirty _ v
  have z : Deal.file x = Print.file X := a.view.file
  have e : board x = X := congrArg (fun v => v.2.1) z
  have m : owns x k = true := by
    rw [owns,z,show Print.file X = (run X).1 by rfl,r,owner,e,a.root,
      c.sound.own,a.member,decide_eq_true_eq.mpr rfl,Bool.or_true]
  obtain ⟨d,w,t⟩ := a.listed.all k (l.trans_le (Nat.le_succ _)) m
  exact ⟨⟨d,w⟩,by rw [h,Nat.add_sub_cancel];exact t.symm⟩

end Site
end NR15.Tier.Deal

