import NR53.RestitchWide
import NR53.RestitchWitness
import NR53.CropShape

/-! At each retained index, the flags, old price criterion and rows correspond to the actual pivot selection, including all axes counted as members. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Restitch
open Matrix Finset Skew Wedge Front Phys Refill Packing
variable {F : Type} [Field F] [DecidableEq F] {n p o r m : ℕ}
  {x : Refill.File F} {i j : Fin n} {tip : Mem ℕ}
  {ι : Type*} {T : ι → ℝ}
open Wedge.Spin
open scoped Classical
variable {α : Spin.Structure (Fin n)} {π q s : Fin n → ℤ}
  {P₀ : FamilyOut F (Fin n)} {B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {L X : Set (Fin n)} {σ : Session F (Fin n)} {D : Postorder.Job F}
  {g : Fin n ≃ Fin D.width} {κ : Archive F (Fin n)} {k : ℕ}
variable {e : Fin m ↪ Fin n} {a h : Fin m}

structure Pass (x : Refill.File F) (σ : Session F (Fin n)) (e : Fin m ↪ Fin n)
    (L : Set (Fin n)) (k : ℕ) (a : Fin m) : Prop where
  valid : k < σ.arg.1.1
  inner : ∀ i, σ.group k i → i ∈ L
  held : Selected x m k a
  area : ∀ i, Selected x m k i ↔ σ.group k (e i)
  length : (x.flags k).2.2.2.1 = σ.duration k
  old : σ.address k = (σ.axes (e a)).val
  pin : (x.flags k).1 = a.val
  step : ∀ i, Selected x m k i → σ.charge k (e i) = σ.charge k (e a) →
    x.vectors k i.val ≠ 0 → σ.bid k (e i) ≤ σ.bid k (e a)

theorem pass (w : Crop.Slots e (D.next g) (Refill.tag x m)) (u : L ⊆ Set.range e)
    (t : Appears (D.session g) k L) :
    ∃ a, Pass x (D.session g) e L k a := by
  obtain ⟨X,y,π,p,s,l,j,v,B,b,r⟩ := t
  obtain ⟨a,rfl⟩ := u (y b)
  have q := Postorder.Job.written r
  have h : k < x.count := q.valid.trans_eq w.length.symm
  have z (i) : Selected x m k i ↔ e i ∈ X := (w.zone _ q.valid _).trans (q.area (e i))
  refine ⟨a,r.valid,fun i d => y ((r.zone i).mp d),(z a).mpr b,fun i =>
    (z i).trans (r.zone _).symm,(w.time _ q.valid).trans (q.time.trans r.time.symm),r.chose,
    w.pin _ q.valid a q.pin,?_⟩
  intro i d p₀ g₀
  have y₀ := (z i).mp d
  rw [r.prices _ y₀,r.prices _ b] at p₀
  apply r.fav _ p₀
  have a₀ : x.vectors k i.val = v (e i) :=
    (rectangle_in x.vectors h i.isLt).symm.trans ((w.row k q.valid i).trans (congrFun q.row _))
  rwa [← a₀]

namespace Pass
variable (b : Pass x σ e L k a)
include b

theorem count (u : L ⊆ Set.range e) :
    Replace.Adaptive.many σ.arg.1.2.1 (σ.arg.1.2.2.1 k) = true ↔
      IndexStack.wide a {i | Selected x m k i} := by
  rw [Replace.Adaptive.many,decide_eq_true_eq]
  apply two_more (f:=fun i => σ.axes (e i)) (enumerate_spec _ _)
    (σ.axes.injective.comp e.injective) (fun i => (b.area i).symm) _ b.held
  intro i h
  obtain ⟨j,rfl⟩ := σ.axes.surjective i
  obtain ⟨l,rfl⟩ := u (b.inner j h)
  exact ⟨l,rfl⟩

end Pass

end NR53.Branched.Restitch
