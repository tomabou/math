import NR15.Root.PlaitSteps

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

theorem plait_common (P : Cable) (u u' : Bool) (a m : ℕ) (tags : Mem (Tag F)) (n : ℕ) :
    (plait P u a m tags n).1 = (plait P u' a m tags n).1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact congrArg (fun p => store p (m+n) (lamp p (a+n) (tags (m+n)))) ih

theorem amounts_le (z : Grows X x y) (h : x.free+m ≤ y.free) :
    amounts x y m ≤ Index.fees y := by
  let f := fun i => x.free+i
  have p : (range m).image f ⊆ y.named := by
    intro i t
    obtain ⟨j,l,rfl⟩ := mem_image.mp t
    have v := mem_range.mp l
    exact (z.count _).mpr (.inr ⟨Nat.le_add_right ..,(Nat.add_lt_add_left v _).trans_le h⟩)
  have f' : Set.InjOn f (range m : Set ℕ) := fun _ _ _ _ e => Nat.add_left_cancel e
  rw [amounts,show (∑ i ∈ range m, fee y (x.free+i)) =
      ∑ i ∈ (range m).image f, fee y i from (sum_image f').symm]
  exact sum_le_sum_of_subset_of_nonneg p (fun _ _ _ => Nat.zero_le _)

def chosen (keep : Mem Bool) : ℕ → Log F → Log F
  | _, [] => []
  | i, t::L => if keep i then t :: chosen keep (i+1) L else chosen keep (i+1) L

variable {keep : Mem Bool} {e : Hint F}
theorem choose_append (keep : Mem Bool) (i : ℕ) (L M : Log F) :
    chosen keep i (L ++ M) = chosen keep i L ++ chosen keep (i+L.length) M := by
  induction L generalizing i with
  | nil => simp [chosen]
  | cons t L ih =>
    simp only [List.cons_append,chosen,List.length_cons,ih,
      show i+(L.length+1)=i+1+L.length by omega]
    split <;> rfl

theorem choose_all (q : ∀ n < L.length, keep (i+n) = true) :
    chosen keep i L = L := by
  induction L generalizing i with
  | nil => rfl
  | cons e L ih =>
    rw [chosen,ite_eq_left (show keep i = true from q 0 (by simp)),ih]
    intro n h
    rw [show i+1+n=i+(n+1) by omega]
    exact q _ (by simpa)

theorem choose_filter (p : Hint F → Bool) (q : ∀ n (m : n < L.length), keep (i+n) = p L[n]) :
    chosen keep i L = L.filter p := by
  induction L generalizing i with
  | nil => rfl
  | cons e L ih =>
    have h : keep i = p e := q 0 (by simp)
    rw [chosen,h,List.filter_cons,ih]
    intro n m
    rw [show i+1+n=i+(n+1) by omega]
    exact q _ (by simpa)

end NR15.Root.Loom
