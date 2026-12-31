import NR53.WideLabReceipt
import NR53.ArchiveTail

/-! The physical execution along a positive sequence is well formed. Once an axis starts growing it cannot be popped later in the same sequence. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Archive.Wide
open Finset Phys.Uncut
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
variable {i j k l n t σ : ℕ} {G G₀ Z : Mem (Pile F)}
variable {u m h : ℕ} {q : Times} {z : Mem (Data F)} {g g₀ g' : Pile F}
  {p : Path F} {a : Rows F}
variable {A : Mem (Event F)} {e : Event F}
variable {x : Cabinet F} {prev : Mem Bool}
variable {c : Cursor F} {d : Directory F} {s : Survey F} {C : Mem (Cursor F)} {b : Block F}

open Skew Skew.Hubs Wedge
open scoped Classical

def Origin (n : ℕ) (x : Cabinet F) : Prop :=
  ∃ (U H : Type) (_ : Fintype U) (D : Family F (Fin n) U) (R : Hubs D H)
    (P : H → FamilyOut F (Fin n)), Stacked R x P

def Timed (x : Cabinet F) (m : ℕ) := ∀ t < m, 0 < leftTime (hopBack^[t] x)

theorem Origin.at_step (a : Origin n x) (d : Timed x m) (e : σ ≤ m) :
    let y := hopBack^[σ] x
    ∃ (U H : Type) (_ : Fintype U) (D : Family F (Fin n) U) (R : Hubs D H)
      (P : H → FamilyOut F (Fin n)), Stacked R y P ∧
        ∀ (_ : Look R y P), ∀ i < n, incoming x σ i = true → flags y i = true := by
  induction σ with
  | zero =>
    obtain ⟨U,H,t,D,R,P,q⟩ := a
    exact ⟨U,H,t,D,R,P,q,by simp [incoming]⟩
  | succ σ ih =>
    obtain ⟨U,H,t,D,R,P,q,_⟩ := ih (Nat.le_of_lt e)
    let _ : Fintype H := Fintype.ofSurjective R.ofAxis (fun k => ⟨R.hub k,R.own k⟩)
    obtain ⟨w⟩ := q.inspect (d σ e)
    rw [Function.iterate_succ_apply']
    exact ⟨_,_,inferInstance,_,w.peel.hubs,w.peel.parts,w.next,fun v => remains w v⟩

theorem Origin.at_event (a : Origin n x) (d : Timed x m) (e : σ < m) :
    Physical (hopBack^[σ] x) n ∧
      ∀ i < n, incoming x σ i = true → flags (hopBack^[σ] x) i = true := by
  obtain ⟨U,H,t,D,R,P,q,v⟩ := a.at_step d e.le
  let _ : Fintype H := Fintype.ofSurjective R.ofAxis (fun k => ⟨R.hub k,R.own k⟩)
  obtain ⟨w⟩ := q.inspect (d σ e)
  exact ⟨physical w,v w⟩

theorem Origin.unused_end (a : Origin n x) (d : Timed x m) (h : 0 < m) :
    Unused n (thin (hopBack^[m] x)).2 := by
  cases m with
  | zero => exact False.elim ((Nat.lt_irrefl _) h)
  | succ m =>
    have b := (a.at_event d (Nat.lt_succ_self _)).1.size
    rw [Function.iterate_succ_apply',← b]
    exact unused_last _

end NR53.Front.Archive.Wide
