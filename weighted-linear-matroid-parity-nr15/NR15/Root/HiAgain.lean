import NR15.Root.HiLeaves

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 Finset
open scoped Classical

namespace Logbook
open NR53 NR53.Front NR53.Phys NR53.Phys.Reader NR53.Phys.Reader.Collect NR53.Branched
open NR53.Branched.Refill NR53.Branched.Restart NR53.Wedge NR53.Repair.Actual Old NR15.Canopy
open NR53.Wedge.Spin NR15.Vote
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n m d o b r p h : ℕ}
  {A : Mat F r p} {w : Fin p → ℤ} {J K : Selection p}
  {S T : Selection r} {L : Prices r h}
  {τ : Reprice.Task (Ordinary.Name p S) n}
  {i j k : Fin n} {x : Tableau F}
  {t : Replace.Packet F} {π s q : Fin n → ℤ}
  {P₀ : FamilyOut F (Fin n)}
  {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α : Spin.Structure (Fin n)}
  {l u : Ordinary.Answer} {v : Addr}
  {z : Depot F} {d₀ : Packing.IndexStack F} {a : Layout p S n}
  {c : Mem F} {e : Fin m ↪ Fin n}
  {y : Refill.File F} {pack : Package F}

open NR53.Wedge.Spin.Fold
variable {f g : Replace.Packet F} {θ : Bool}

open NR15.Cedar
variable {o₀ : ℕ} {X : Tableau F} {I : Set ℕ}

open NR15.Laurel
variable {R : Request F} {ν : Reprice.Task (Ordinary.Name p S) m}

local notation "depthZ" => Prod.snd (Prod.fst (Prod.fst (Prod.fst (Prod.fst z))))
local notation "identity" => Function.Embedding.refl (Fin n)

open NR53.Phase
variable {B : Matrix (Fin n) (Fin n) F}

variable [NeZero n]

open NR53.Skew Matrix
variable {D C : Matrix (Fin n) (Fin n) F}

theorem unchanged (m : Holds A w L J S a d v l x)
    (c₀ : Masks u J S) (e₀ : Tight A w L J S J S) :
    (Branched.replace (revision n r p v l u x)).1 = x.1 ∧
    ∀ i : Fin n, (Branched.replace (revision n r p v l u x)).2 i.val = x.2 i.val := by
  obtain ⟨_,_,b,q,_⟩ := m.form
  have a₀ := m.names.valid m.mask c₀ b q e₀
  let z := instruction (revision n r p v l u x)
  have h : (Flip.build z).2.1.1 = 0 := by
    by_contra! e
    obtain ⟨t,g⟩ := (Flip.planned a₀).chosen.valid _ (Nat.pos_of_ne_zero e)
    exact Cedar.unchanged _ _ _ (List.mem_reverse.mp ((a₀.mask ⟨_,t⟩).mp g))
  refine ⟨?_,?_⟩
  · change Flip.run z = _
    rw [Flip.run,Flip.finish,ite_eq_left h]
    rfl
  intro i
  exact (congrFun (m.names.negate m.mask c₀ x.2) i).trans (ite_eq_right (Cedar.unchanged _ _ _))

def cut (c : Mem F) (C : Matrix (Fin n) (Fin n) F) :=
  Matrix.of fun i j => if c i.val = 0 ∧ c j.val = 0 then C i j else 0

namespace SortedAt
variable (a₀ : SortedAt n d R)
include a₀

theorem stencil (i j : Fin n) (q : i.val < d) :
    (refresh R).1.table.1.2.2 i.val j.val =
      if (copy R).2.2 i.val = 0 ∧ (copy R).2.2 j.val = 0
        then R.2.1.1.2.2 i.val j.val else 0 := by
  let x := (copy R).1
  have p : x.width = n := a₀.align.size
  have h : x.rows = d := a₀.high
  have l (i : Fin n) : x.label i.val = i.val := a₀.align.label i
  change cleanGrid x.rows x.width (copy R).2.2 x.block i.val j.val = _
  rw [cleanGrid,Shrink.block,p,h,rectangle_in _ q j.isLt,rectangle_in _ q j.isLt,l,l]
  by_cases u : (copy R).2.2 i.val = 0 <;> simp [u,x] <;> rfl

theorem bit (i : Fin n) :
    (refresh R).1.table.1.2.1 i.val = R.2.1.1.2.1 i.val := by
  let x := (copy R).1
  have p : x.width = n := a₀.align.size
  change tab false x.width (fun i => decide (i < x.rows)) i.val = _
  rw [tab_in _ _ (i.isLt.trans_eq p.symm)]
  exact Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans (a₀.align.row i))

theorem charge (i : Fin n) (g : (copy R).2.2 i.val = 0) :
    (refresh R).1.table.2 i.val = R.2.1.2 i.val := by
  let x := (copy R).1
  have p : x.width = n := a₀.align.size
  change tab 0 x.width (fun k => if (copy R).2.2 k = 0 then x.table.2 k else 0) i.val = _
  have l : x.label i.val = i.val := a₀.align.label i
  rw [tab_in _ _ (i.isLt.trans_eq p.symm),ite_eq_left g,Shrink.table]
  dsimp only
  rw [tab_in _ _ (i.isLt.trans_eq p.symm),l]
  rfl

theorem raw :
    readable n (refresh R).1.table = cut (copy R).2.2 (readable n R.2.1) := by
  have y (i : Fin n) (b : R.2.1.1.2.1 i.val = true) : i.val < d :=
    ((a₀.align.row i).mpr b).trans_eq a₀.high
  ext i j
  simp only [readable,Matrix.of_apply,Flip.cell,a₀.bit,cut]
  by_cases s : R.2.1.1.2.1 i.val = true
  · rw [ite_eq_left s,ite_eq_left s,a₀.stencil _ _ (y _ s)]
  rw [ite_eq_right s,ite_eq_right s]
  by_cases t : R.2.1.1.2.1 j.val = true
  · rw [ite_eq_left t,ite_eq_left t,a₀.stencil _ _ (y _ t)]
    by_cases p : (copy R).2.2 i.val = 0 <;> by_cases b : (copy R).2.2 j.val = 0 <;> simp [p,b]
  rw [ite_eq_right t,ite_eq_right t,ite_self]

end SortedAt
end Logbook
end NR15.Root.High
