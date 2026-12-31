import NR53.TidyPivot
import NR53.FlipLast

/-! The physical leaf addresses are exactly the real paired axes. Their prices enter the same cost equality as the original completion. -/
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

section

structure Aligned (a : Layout p S n) (α : Spin.Structure (Fin n)) : Prop where
  zone : α.zone = Set.range a.leg
  closed : ∀ V, α.Closed (a.order V)

namespace Aligned
variable (e : Aligned a α)
include e

theorem restrict (u : T ⊆ S) : Aligned (a.restrict u) α := ⟨e.zone,e.closed⟩

theorem real (V : Selection p) : ∀ i ∈ a.order V, i ∈ α.zone := by
  intro i v
  obtain ⟨j,_,c,rfl⟩ := a.real.mp v
  rw [e.zone]
  exact ⟨_,rfl⟩

theorem separate (T : Selection r) : ∀ i ∈ a.cuts T, i ∉ α.zone := by
  intro i h
  obtain ⟨j,_,rfl⟩ := a.single.mp h
  rw [e.zone]
  rintro ⟨k,g⟩
  exact a.apart _ _ g

end Aligned

theorem Rates.fee (d : Rates a J w L π) (V : Selection p) :
    weight π (a.order V) = ∑ i ∈ V, pairFee J w i := by
  have t (l : List (Fin p)) : weight π (Spin.legs a.leg V l) =
      (l.map (fun i => if i ∈ V then pairFee J w i else 0)).sum := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      by_cases u : i ∈ V
      · rw [Spin.legs,ite_eq_left u,weight_cons,weight_cons,← add_assoc,d.pair,ih,
          List.map_cons,List.sum_cons,ite_eq_left u]
      · simp [Spin.legs,u,ih]
  rw [Layout.order,t,← List.sum_toFinset _ (nodup_toList _),toList_toFinset,← sum_filter]
  simp

theorem Rates.zero (d : Rates a J w L π) (m : ∀ i ∉ α.zone, q i = π i)
    (u : Aligned a α) (b : Tight A w L J S K T) :
    weight π (a.order (J ∆ K)) + weight q (a.cuts T) = 0 := by
  rw [d.fee,Spin.Rule.reweight (a.cuts T) q π (fun i h => m i (u.separate _ _ h)),
    d.block b.sub,symmDiff_symmDiff_cancel_left,b.exactCost,mul_zero]

end

/-! All graded entries of the computed tableau, including the implicit transpose, are read at their real addresses. The existence of a cleaned dictionary is an invariant of that tableau. -/
def signs (side : Fin n → Bool) (i : Fin n) : ℤ := if side i then 1 else -1

theorem side_change (side : Fin n → Bool) (u : List (Fin n)) :
    signs (Spin.switched side u.reverse) = Spin.twist u (signs side) := by
  funext i
  by_cases v : i ∈ u <;> cases h : side i <;> simp [signs,Spin.switched,Spin.twist,v,h]

def readable (n : ℕ) (x : Tableau F) : Matrix (Fin n) (Fin n) F :=
  Matrix.of fun i j => Flip.cell x.1 i.val j.val

end NR53.Branched
