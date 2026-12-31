import NR53.WindowTrial
import NR53.Strip

/-! The numerical output is usable a second time. The masked tight matrix is reconstructed from the uncut entries without consulting old matrices or reading an array outside its rectangle. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched
open Finset Matrix Skew Skew.Hubs Wedge Front
variable {F : Type} [Field F] {r p h n : ℕ} {A : Mat F r p} {J K : Selection p}
  {S T : Selection r} {w : Fin p → ℤ} {L L' : Prices r h}
  {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {f : Fin n → Prop} {m : Fin n → Fin n}
  {d : Mem ℕ} {g : ↥S → Fin n} {i j : ↥S} {M : ℕ}
variable [DecidableEq F] {z : Depot F} {live : Mem Bool} {b : Mem ℕ}
open Phys
variable {τ : Reprice.Task (Ordinary.Name p S) n}
  {C : Matrix (Fin n) (Fin n) F} {s : Fin n → ℤ}
namespace Window
open Front.Look Phys.Uncut
variable {v : Grid F} {δ : ℝ} {K₀ N₀ s₀ t : ℕ}
open Forest Phase Locations Graph
variable {I : Type*} {X : I → Job F} {V : I → Grid F} {T : I → ℝ}
  {K₁ N₁ s₁ M₁ : I → ℕ} {x : Job F}
variable {c : Cabinet F} {r₀ : Fin n → Fin n}
  {B : Matrix (Fin n) (Fin n) F} {m₀ : (Fin n → F) →ₗ[F] (Fin n → F)}
  {y : Cabinet F × Grid F} {Y : I → Cabinet F × Grid F}

def expose (y : Cabinet F × Grid F) : Drive F :=
  let x := y.1.1.1
  let a := x.1.1
  let f := rectangle a.1.2 a.1.1 (fun i j => if a.2.1 i = a.2.1 j then 0 else y.2 (i+1) (j+1))
  (((a.1,a.2.1,f,a.2.2.2),x.1.2),x.2)

theorem screen (h : Stacked R c P)
    (q : Uncut C r₀ (piles n c) (Wedge.home R) D.B B m₀)
    (g : Depicts c.1.1.1.1.1.2 B D.c v) :
    litData (expose (thin c,v)) = litData c.1.1 := by
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))
  apply rectangle_congr
  intro i j l e
  change i < c.1.1.1.1.1.2 at l
  change j < c.1.1.1.1.1.1 at e
  have w : (expose (thin c,v)).1.1.2.2.1 i j = c.1.1.1.1.2.2.1 i j := by
    simp only [expose,thin,thinPacket,thinData,rectangle_in _ l e]
    exact visible h q g ⟨i,l.trans_le h.root.data.bound⟩ ⟨j,e.trans_eq h.root.data.length⟩ l
  unfold trimCell
  rw [w]
  rfl

theorem reused (a : Phys.Uncut.Completed C r₀ c y) (d : Mem ℕ) :
    Stored (close (conclude c) d) y.2 ∧ litData (expose y) = litData (conclude c).1.1 := by
  obtain ⟨U,H,inst,D,R,P,B,M,h,q,g⟩ := a.table
  constructor
  · have e : axes (close (conclude c) d) = n := h.root.data.length
    have l : (close (conclude c) d).1.1.1.1.1 = n := e
    refine ⟨?_,?_,?_⟩
    · rw [e]
      rw [← (printed h.root.data).1,← (printed h.root.data).2] at q
      exact ⟨_,_,_,_,q,fun i => (g.source i).trans (h.root.data.input i).symm,g.value⟩
    · rw [anchored,l]
      exact a.ordered
    rw [e]
    exact a.height
  change litData (expose (y.1,y.2)) = _
  rw [a.metadata]
  exact screen h q g

theorem final_dims (c : Cabinet F) : (conclude c).1.1.1.1.1 = c.1.1.1.1.1 := by
  unfold conclude
  generalize checks c = k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',← ih]
    unfold tick
    split <;> rfl

end Window

end NR53.Branched
