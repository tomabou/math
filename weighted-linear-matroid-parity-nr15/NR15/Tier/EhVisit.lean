import NR15.Tier.EgBudget
import NR53.WideLabVisitBook
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery.Book.Double
open Finset Substitute Substitute.Pool NR53.Recovery.Labels Mid Force
variable {F W : Type} [Field F] [DecidableEq F] {J K : Type*} {s : ℝ}
  {a : Argument F} {z : Region} {u : ℕ}

open Pins
variable {w : Directory F J} {i : J} {V : Type} [Fintype V] [DecidableEq V]

variable {C : Return F → Prop}

inductive Built : Visit F → Prop
  | install {r : Visit F} (s : Set (Visit F))
      (b : Budgeted (arrive r.arg) r.region r.links)
      (localProof : ∀ t : Set (Visit F), s ⊆ t → ∀ h : r ∈ t, Nonempty (Circuit (directory t) ⟨r,h⟩))
      (prior : ∀ j ∈ s, Built j) : Built r

def registry (F : Type) [Field F] [DecidableEq F] : Set (Visit F) := {r | Built r}

def Serves (a : Argument F) (z : Region) (C : Return F → Prop) : Prop :=
  ∃ (f : ℕ → Option z.H) (c : Return F → Prop),
    Built (F:=F) ⟨a,z,f,c⟩ ∧ ∀ y, c y → C y

theorem built {r : Visit F} (b : Budgeted (arrive r.arg) r.region r.links)
    (k : ∀ t, registry F ⊆ t → ∀ h : r ∈ t, Nonempty (Circuit (directory t) ⟨r,h⟩)) : Built r :=
  .install (registry F) b k (fun _ e => e)

theorem in_budget (i : ↥(registry F)) :
    Budgeted ((directory (registry F)).arg i) ((directory (registry F)).zone i)
      ((directory (registry F)).ref i) := by
  obtain ⟨v,y⟩ := i
  cases (show Built v from y) with
  | install _ b _ _ => exact b

theorem in_origin (i : ↥(registry F)) : Nonempty (Circuit (directory (registry F)) i) := by
  obtain ⟨v,y⟩ := i
  cases (show Built v from y) with
  | install s _ p l => exact p _ l y

theorem Serves.found (h : Serves a z C) {t : Set (Visit F)} (i : registry F ⊆ t) :
    ∃ j, (directory t).raw j = a ∧ (directory t).zone j = z ∧
      ∀ y, (directory t).claim j y → C y := by
  obtain ⟨f,c,u,k⟩ := h
  exact ⟨⟨⟨a,z,f,c⟩,i u⟩,rfl,rfl,k⟩

theorem Serves.mono {B : Return F → Prop} (h : Serves a z C) (i : ∀ y, C y → B y) :
    Serves a z B := by
  obtain ⟨f,c,u,k⟩ := h
  exact ⟨f,c,u,fun y e => i _ (k y e)⟩



abbrev atlas (F : Type) [Field F] [DecidableEq F] := directory (registry F)

def Solves (δ : ℝ) (p : Solver F) (C : ℕ) :=
  ∀ (a : Argument F) (z : Region) (q : Return F → Prop), Serves a z q →
    q (p.run a).1 ∧ ((p.run a).2:ℝ) ≤ C * bill (9/4+δ) z (count a) (p.run a).1

theorem program (F : Type) [Field F] [DecidableEq F] {δ : ℝ} (h : 0 < δ) :
    ∃ (p : Solver F) (C : ℕ), Solves δ p C := by
  obtain ⟨p,C,b⟩ := charged (w:=atlas F) in_budget (fun i => (in_origin i).some) h
  refine ⟨p,C,?_⟩
  intro a z y w₀
  obtain ⟨i,rfl,rfl,l⟩ := w₀.found Set.Subset.rfl
  exact ⟨l _ (b i).1,(b i).2⟩

end NR53.Recovery.Book.Double

