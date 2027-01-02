import NR53.PrintSource
import NR53.LedgerCore

/-! Both structures represent the same field matrix and axis colours, including at zero entries. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched
open Finset Matrix Skew Skew.Hubs Wedge Front
variable {F : Type} [Field F] {r p h n : ℕ} {A : Mat F r p} {J K : Selection p}
  {S T : Selection r} {w : Fin p → ℤ} {L L' : Prices r h}
  {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {f : Fin n → Prop} {m : Fin n → Fin n}
  {g : ↥S → Fin n} {i j : ↥S} {M : ℕ}
variable [DecidableEq F] {live : Mem Bool}
open Phys
variable {τ : Reprice.Task (Ordinary.Name p S) n}
  {C : Matrix (Fin n) (Fin n) F} {s : Fin n → ℤ}
open scoped symmDiff
variable {V Y : Selection p} {Z : Selection r} {i₀ : Fin n}
variable {a : Layout p S n} {π : Fin n → ℤ}
open Ordinary
variable {l : Answer} {o : Switch}
open Phase
variable {d : ℕ} {side : Fin n → Bool}

open Packing
variable {y : Surface F} {d₀ : IndexStack F} {opt : ℕ × ℕ × Bool}

def shades (n : ℕ) (x : Tableau F) := signs (fun i : Fin n => x.1.2.1 i.val)

structure InSync (a : Layout p S n) (C : Matrix (Fin n) (Fin n) F)
    (s : Fin n → ℤ) (x : Tableau F) : Prop where
  fields : readable n x = C
  axes : shades n x = s
  pair : Twin a s

structure Genuine (A : Mat F r p) (w : Fin p → ℤ) (L : Prices r h) (J : Selection p)
    (S : Selection r) (l : Answer) (y : Surface F) (d₀ : IndexStack F) : Prop where
  sparse : Light S y.1
  ready : Ready A w J S L y.1
  shared : ∃ (n : ℕ) (τ : Reprice.Task (Name p S) n)
      (C : Matrix (Fin n) (Fin n) F) (s : Fin n → ℤ),
      Source A w J S τ C s y.1 ∧ Holds A w L J S (layout τ) y.1.1.1.1.1.2 y.2.2 l y.2.1 ∧
        Indexed τ y.1 d₀ ∧ InSync (layout τ) C s y.2.1

namespace Genuine
variable (e : Genuine A w L J S l y d₀)
include e

theorem documented : Documented A w L J S l y d₀ := by
  obtain ⟨n,τ,C,s,q,v,k,_⟩ := e.shared
  exact ⟨e.sparse,e.ready,n,τ,C,s,q,v,k⟩

theorem same {j : ℕ} {N : Prices r j} (h : N.price = L.price) :
    Genuine A w N J S l y d₀ := by
  obtain ⟨n,τ,C,s,q,v,k,x⟩ := e.shared
  refine ⟨e.sparse,(e.documented.rooted.same h).ready,n,τ,C,s,q,
    ⟨v.names,v.mask,v.form,v.cost.pair,?_⟩,k,x⟩
  rw [h]
  exact v.cost.solo

end Genuine

end NR53.Branched
