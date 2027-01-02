import NR53.PrintSync

/-! Tracking the actual price split of every original pair through a pivot. -/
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
open Ordinary
variable {v : Addr} {l u : Answer} {o : Switch}
open Phase
variable {d : ℕ} {side : Fin n → Bool}
variable {x : Tableau F} {α : Spin.Structure (Fin n)} {q : Fin n → ℤ}
  {B : Matrix (Fin n) (Fin n) F}
open Reader
local notation "rc" => (Sum.inl : Fin p → Name p S)

theorem Twin.turn (t : Twin a s) (e : T ⊆ S) (V : Selection p) :
    Twin (a.restrict e) (Spin.twist (a.used V T) s) := by
  intro i
  have m (b : Bool) : a.leg (i,b) ∈ a.used V T ↔ i ∈ V := by
    rw [Layout.used,List.mem_append,a.real]
    constructor
    · rintro (⟨k,u,l,q⟩|g)
      · have h : i = k := congrArg Prod.fst (a.pair q)
        exact h.symm ▸ u
      · exact ((a.singles T).2 i b g).elim
    · exact fun u => .inl ⟨i,u,b,rfl⟩
  simp only [Layout.restrict,Spin.twist,m,t i]

end NR53.Branched
