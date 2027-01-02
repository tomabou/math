import NR53.PivotLayout
import NR53.PivotMeaning

/-! The physical block pivot transports every completion and the exact pair and singleton prices. A single alternating form works for all future toggles after deleting the consumed units. -/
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
variable [DecidableEq F] {z : Depot F} {live : Mem Bool}
open Phys
variable {τ : Reprice.Task (Ordinary.Name p S) n}
  {C : Matrix (Fin n) (Fin n) F} {s : Fin n → ℤ}
open scoped symmDiff
variable {V Y : Selection p} {Z : Selection r} {x : Fin n}
variable {a : Layout p S n} {π : Fin n → ℤ}

theorem physical_eq (c : Alt C) : Spin.physical (matrixForm c) = C := by
  ext i j
  exact matrix_at c i j

theorem Layout.after (a : Layout p S n) (e : T ⊆ S) (z : Z ⊆ T) (Y : Selection p) :
    {i | i ∈ a.order Y ++ (a.restrict e).cuts Z ++ a.cuts T} = a.domain Y Z := by
  ext i
  change i ∈ a.order Y ++ (a.restrict e).cuts Z ++ a.cuts T ↔ i ∈ a.order Y ++ a.cuts Z
  rw [List.append_assoc,List.mem_append,(a.split_off e z).2,List.mem_append]

namespace BaseForm
variable (b : BaseForm A J S a C)
include b

theorem rotate (q : Rates a J w L π) (e : Tight A w L J S (J ∆ V) T) :
    ∃ B : Matrix (Fin n) (Fin n) F,
      Spin.Principal (a.used V T).reverse C B ∧
      BaseForm A (J ∆ V) T (a.restrict e.sub) B ∧
      Rates (a.restrict e.sub) (J ∆ V) w L (Spin.twist (a.used V T) π) := by
  have t : Regular (Spin.corner (Spin.physical (matrixForm b.alt)) (a.used V T)) := by
    rw [physical_eq,Layout.corners]
    exact (b.test _ _ e.sub).mpr e.basis
  have z := q.block (V:=V) e.sub
  rw [e.exactCost,mul_zero] at z
  obtain ⟨G,c,y⟩ := Spin.supports (A:=matrixForm b.alt) (S:=V)
    a.pair (nodup_toList (univ : Finset (Fin p))) (fun _ => by simp)
    (a.even b.basis e.basis e.sub) (a.singles T) t (pairFee J w) π z
  rw [physical_eq] at c
  refine ⟨_,c,⟨e.basis,G.table_alt _,?_⟩,q.pivot _ _⟩
  intro Y Z h
  have l := a.split_off e.sub h
  have m := (y Y ((a.restrict e.sub).cuts Z) ((a.restrict e.sub).singles Z) l.1).1
  rw [physical_eq,Layout.corners,Layout.corners,
    show {i | i ∈ Spin.legs a.leg (V ∆ Y) univ.toList ++
        (a.restrict e.sub).cuts Z ++ a.cuts T} = a.domain (V ∆ Y) Z from a.after e.sub h _,
    b.test _ _ (h.trans e.sub),← symmDiff_assoc] at m
  exact m

theorem pivot (q : Rates a J w L π) (e : Tight A w L J S K T) :
    ∃ B : Matrix (Fin n) (Fin n) F,
      Spin.Principal (a.used (J ∆ K) T).reverse C B ∧
      BaseForm A K T (a.restrict e.sub) B ∧
      Rates (a.restrict e.sub) K w L (Spin.twist (a.used (J ∆ K) T) π) := by
  have t : Tight A w L J S (J ∆ (J ∆ K)) T := by rwa [symmDiff_symmDiff_cancel_left]
  have m := b.rotate q t
  obtain ⟨N,r,z,c⟩ := m
  refine ⟨_,r,?_,?_⟩
  · change BaseForm A _ T (a.restrict e.sub) N at z
    rwa [symmDiff_symmDiff_cancel_left] at z
  · change Rates (a.restrict e.sub) _ w L _ at c
    rwa [symmDiff_symmDiff_cancel_left] at c

end BaseForm

end NR53.Branched
