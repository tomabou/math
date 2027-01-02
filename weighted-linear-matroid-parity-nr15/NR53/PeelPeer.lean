import NR53.PeelFactors
import NR53.PeelBase

/-! Pair coordinates are derived from the original pair labels. An unused or singleton axis is its own mate. -/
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
variable {m₀ : Bool} {t : Replace.Packet F} {y : Revision F}
  {P₀ : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {H₀ : Form F (Fin n → F)}
open Spin.Fold
variable {xs : List (Slip F (Fin n))} {β : Spin.Structure (Fin n)}
  {B₀ E₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}

open scoped Classical
namespace Layout

def peer (a : Layout p S n) (x : Fin n) :=
  if h : x ∈ Set.range a.leg then a.leg (h.choose.1, !h.choose.2) else x

theorem peer_leg (a : Layout p S n) (i : Fin p) (b : Bool) :
    a.peer (a.leg (i,b)) = a.leg (i,!b) := by
  have y : a.leg (i,b) ∈ Set.range a.leg := ⟨_,rfl⟩
  rw [peer,dite_eq_left y,a.pair y.choose_spec]

theorem peer_other {x : Fin n} (e : x ∉ Set.range a.leg) : a.peer x = x := by rw [peer,dite_eq_right e]

theorem same_side (t : Twin a (signs side)) (i : Fin n) : side (a.peer i) = side i := by
  by_cases h : i ∈ Set.range a.leg
  · obtain ⟨⟨j,b⟩,rfl⟩ := h
    rw [peer_leg]
    have w := t j
    cases b <;> cases r : side (a.leg (j,false)) <;> cases u : side (a.leg (j,true)) <;>
      simp [signs,r,u] at w ⊢
  rw [peer_other h]

theorem one (a : Layout p S n) (i : Fin p) (k : Fin n) :
    k ∈ a.order {i} ↔ k ∈ ({a.leg (i,false),a.leg (i,true)} : Set (Fin n)) := by
  rw [a.real]
  constructor
  · rintro ⟨j,h,b,rfl⟩
    obtain rfl := mem_singleton.mp h
    cases b <;> simp
  rintro (rfl|rfl)
  · exact ⟨_,mem_singleton_self i,false,rfl⟩
  exact ⟨_,mem_singleton_self i,true,rfl⟩

theorem peers (g : Ledger xs α π q s P₀ A₀) (d : Aligned a α) : Partners a.peer (twos xs) := by
  intro b u
  have e := g.under _ (List.mem_filter.mp u).1
  have r := e.2 e.1
  rw [d.zone] at r
  obtain ⟨⟨i,c⟩,w⟩ := r
  have g₀ := g.complete_pair u (d.closed {i}) (a.one i) e.1
    (a.real.mpr ⟨i,mem_singleton_self _,c,w.symm⟩)
  have f : a.leg (i,false) ≠ a.leg (i,true) :=
    fun e => Bool.false_ne_true (congrArg Prod.snd (a.pair e))
  rw [g₀,← w,peer_leg,peer_leg]
  cases c
  · exact ⟨rfl,f,rfl⟩
  exact ⟨Set.pair_comm ..,f.symm,rfl⟩

end Layout

end NR53.Branched
