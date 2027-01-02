import NR15.Tier.WnPages
import NR53.TieLabLiftRestore
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Radius
open NR53 NR53.Repair NR53.Repair.Actual
open Finset Matrix Module Skew Skew.Hubs Front Wedge Wedge.Spin Phys Classical Packing
open Phys.Bands Wedge.Spin.Fold Phys.Reader Branched Branched.Reduce
open Postorder Postorder.Split Contacts.Remap
variable {F : Type} [Field F] [DecidableEq F] {n m c l k o d i j t e : ℕ}
  {κ κ' : Replace.Packet F} {lit : Mem Bool} {g h : Fin n → Bool}
  {x : Postorder.Job F} {δ : Postorder.Split.Table}

variable {e₀ : Fin m ↪ Fin n} {bit : ℕ → Bool} {δ' : Postorder.Split.Table}
open Wedge.Spin.Crop

theorem EvenRows.crop (v : Back.Clip e₀ (orderTag n κ) (orderTag m κ') c)
    (e : o < κ'.1) (d : t < κ'.1)
    (h : EvenRows g κ (c+o) (c+t)) :
    EvenRows (g ∘ e₀) κ' o t := by
  intro i a
  exact (v.area o e i).trans ((h _ a).trans (v.area t d i).symm)

theorem EvenRows.enlarge (v : Back.Clip e₀ (orderTag n κ) (orderTag m κ') c)
    (e : o < κ'.1) (d : t < κ'.1)
    (l : ∀ o < κ'.1, Peel.zone n κ (c+o) ⊆ Set.range e₀)
    (h : EvenRows (g ∘ e₀) κ' o t) :
    EvenRows g κ (c+o) (c+t) := by
  intro i a
  by_cases r : i ∈ Set.range e₀
  · obtain ⟨i,rfl⟩ := r
    exact (v.area o e i).symm.trans ((h i a).trans (v.area t d i))
  exact iff_of_false (mt (fun w => l o e w) r) (mt (fun w => l t d w) r)

theorem Uniform.clip {b : ℕ} (q : Uniform g κ δ bit)
    (v : Back.Clip e₀ (orderTag n κ) (orderTag m κ') c)
    (l : ∀ o < κ'.1, Peel.zone n κ (c+o) ⊆ Set.range e₀)
    (a : ∀ k < δ'.1, b+k < δ.1)
    (w : ∀ k < δ'.1, ∀ o, InSpan δ' k o → o < κ'.1 ∧ InSpan δ (b+k) (c+o)) :
    Uniform (g ∘ e₀) κ' δ' (fun o => bit (c+o)) := by
  constructor
  · intro k e o t h r
    obtain ⟨s,f⟩ := w k e _ h
    obtain ⟨s',f'⟩ := w k e _ r
    exact EvenRows.crop v s s' (q.flat _ (a k e) _ _ f f')
  intro k e j d o t h r p y
  obtain ⟨s,f⟩ := w k e _ h
  obtain ⟨s',f'⟩ := w j d _ r
  exact Nat.add_left_cancel (q.apart _ (a k e) _ (a j d) _ _ f f'
    (EvenRows.enlarge v s s' l p) y)

end NR15.Radius
