import NR15.Root.Ribbon

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Loom
open NR53 NR15.Run Finset NR15.Root.Flag Flag.Symbol Flag.Symbol.Sheet
open NR15.Root.Index (Job)
open NR15.Root.Flag.Wires (evaluate write)

variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {X D R V S T : Finset ℕ} {i j k l a b c m n p q r h : ℕ} {d u z : Bool}
    {x y w : Sheet F} {J : Net.Plan} {L M H : Log F} {t : Tag F}
    {v : ℕ → I → F} {g : I → F} {χ : I → Bool} {price : I → ℤ} {η : ℕ → Finset I}
    {C C' : Wires.Code F} {o : Wires.Gate F} {mem : Mem F}

variable {P P' : Cable} {s s' : Program F}

variable {line : ℕ → Bool × ℤ} {shade : I → Bool × ℤ} {tags : Mem (Tag F)}

variable {keep : Mem Bool} {e : Hint F} {logs : Mem (Index.Message F)}

theorem Powered.on (e₀ : Powered X D y v P b u C g mem) (z : Licensed X D y L)
    (m : j < L.length) (f : Lit u (P L[j].1.1).2.1) (w : keep (i+j) = true) :
    evaluate (lay P u b keep i L C) mem (lamp P (b+(i+j)) L[j].1).1 =
      g ⬝ᵥ route v L[j].1 := by
  induction L generalizing i C j with
  | nil => simp at m
  | cons e L ih =>
    rw [lay]
    cases j with
    | zero =>
      obtain ⟨a,t⟩ := e₀.first (i:=i) (keep:=keep) (z e List.mem_cons_self) f w
      simp only [Nat.add_zero,List.getElem_cons_zero]
      rw [prior t,a]
    | succ j =>
      rw [show i+(j+1)=i+1+j by omega] at w ⊢
      exact ih (e₀.more _ _ _) (fun _ a => z _ (.tail _ a)) (by simpa using m) f w

def costs (u : Bool) (y : Sheet F) (L : Log F) := if u then y.lights L else L.length
theorem costs_cons (u : Bool) (y : Sheet F) (e : Hint F) (L : Log F) :
    costs u y (e::L) = costs u y [e] + costs u y L := by
  cases u <;> simp [costs,lights,add_comm]
variable (ink : ∀ j ∈ y.named, (P j).2.1 = y.ink j)
include ink

theorem one (z : Source X y e.1 ∨ e.1.1 ∈ D ∧ e.1.2.2 = 0) :
    (extend C P b u e.1).1 ≤ C.1 + costs u y [e] := by
  rw [extend]
  split
  next l =>
    obtain ⟨m,d⟩ := use_iff.mp l
    have r := z.resolve_right (fun q => d q.2)
    cases u
    · exact le_rfl
    have t := (ink _ r.refs.1).symm.trans (m rfl)
    simp [costs,put,charged,d,black,t]
  exact Nat.le_add_right .. 

theorem lay_size (z : Licensed X D y L) :
    (lay P u b keep i L C).1 ≤ C.1 + costs u y (chosen keep i L) := by
  induction L generalizing i C with
  | nil => exact Nat.le_add_right ..
  | cons e L ih =>
    rw [lay,chosen,runGate]
    have p : Licensed X D y L := fun _ r => z _ (.tail _ r)
    split
    · rw [costs_cons,← add_assoc]
      exact (ih p).trans (Nat.add_le_add_right (one ink (z e List.mem_cons_self)) _)
    exact ih p

end NR15.Root.Loom
