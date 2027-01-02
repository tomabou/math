import NR15.Root.PublishPaid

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

variable {B : Pack F} {z₀ y₀ : Sheet F} {θ ψ : ℕ → F} {J₁ J₂ : Net.Plan}
  {k₀ : I} {v₀ : Index.Receipt}

def delta (F : Type) [Field F] (j : ℕ) := store (fun _ => (0:F)) j 1

def trigger (y z : Sheet F) (j : ℕ) := compute y z (delta F j)

def struck (tags : Mem (Tag F)) (j b : ℕ) :=
  scan (delta F j) (fun i θ => store θ (b+i) (route θ (tags (b+i))))
theorem strike (g : Good X y) (v : Grows X y z₀) (q : ∀ i ∈ z₀.named, tags i = z₀.expression i)
    (n : ℕ) (w : y.free+n ≤ z₀.free) :
    ∀ i, struck tags j y.free n i = if i < y.free+n then trigger y z₀ j i else delta F j i := by
  induction n with
  | zero =>
    intro i
    split
    next h => exact (compute_old h _).symm
    rfl
  | succ n ih =>
    have h : y.free+n < z₀.free := by omega
    have l := (v.count _).mpr (Or.inr ⟨Nat.le_add_right ..,h⟩)
    have u := v.new _ l (fun e => (g.1.early _ e).not_ge (Nat.le_add_right ..))
    have r (i) := ih (by omega) i
    intro i
    change store (struck tags j y.free n) (y.free+n)
      (route (struck tags j y.free n) (tags (y.free+n))) i = _
    by_cases e : i = y.free+n
    · subst i
      rw [store_same,ite_eq_left (by omega : y.free+n < y.free+(n+1)),q _ l,route,
        r _,r _,ite_eq_left u.early.1,ite_eq_left u.early.2]
      exact (compute_new (Nat.le_add_right ..) h u.early (delta F j)).symm
    rw [store_other _ _ e,r]
    split_ifs <;> first | rfl | omega

theorem strike_eq (g : Good X y) (v : Grows X y z₀)
    (q : ∀ i ∈ z₀.named, tags i = z₀.expression i) :
    struck tags j y.free (z₀.free-y.free) = trigger y z₀ j := by
  have r := Nat.add_sub_of_le v.ext.later
  funext i
  rw [strike g v q _ r.le,r]
  split
  · rfl
  next h =>
    unfold trigger
    rw [compute,dif_neg (fun w => h w.2.1)]

end NR15.Root.Loom
