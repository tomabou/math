import Rank2.OnlineBatch.Every

/-! The initial register function of a full scan is irrelevant. Hence a
new output dictionary need never copy a previous version. -/
set_option autoImplicit false
namespace Rank2.Online
open Large
variable {I α : Type} {A W C : Wire} [Fintype I] [Address I] [Listing I] [DecidableEq I]
    {a c : ℕ}

omit [Address I] [Listing I] in
theorem array_agrees (p : I → Flow A A α) (d e : I → α) (l : List I)
    (k u : (I → α) → Code (Both W A) C)
    (h : ∀ r s : I → α, (∀ i ∈ l, r i=s i) → k r=u s) :
    (Flow.array p d l).compile k = (Flow.array p e l).compile u := by
  induction l generalizing k u with
  | nil =>
    rw [Flow.array,Flow.array]
    exact h d e (by simp)
  | cons i l ih =>
    simp only [Flow.array,Flow.bind,Flow.note]
    refine congrArg (p i).compile (funext fun t => ?_)
    apply ih
    intro r s hrs
    refine congrArg (Code.keep _) (congrArg (Code.seq _) (h _ _ ?_))
    intro j hj
    by_cases ht : j=i
    · subst j;simp
    rw [Function.update_of_ne ht,Function.update_of_ne ht]
    exact hrs j ((List.mem_cons.mp hj).resolve_left ht)

omit [Listing I] in
theorem every_eq (p : I → Flow A A α) (d e : I → α) :
    Flow.everyAll p d = Flow.everyAll p e := by
  refine congrArg Flow.mk ?_
  funext C W k
  refine array_agrees p d e _ k k ?_
  intro u v huv
  exact congrArg k (funext fun i => huv i (mem_ordered.mpr (Finset.mem_univ _)))

@[macro_inline] def EF.everyFresh {p : I → Flow A A α} (d : I → α) (j : α)
    (e : ∀ i, EF (p i) (c-Listing.fee I-(Listing.fee I+1+1)) a)
    (hc : a+1+Listing.fee I+(Listing.fee I+1+1) ≤ c := by decide) :
    EF' (Flow.everyAll p d) (Slots.view id) c
      (1+Listing.fee I+1+(Listing.fee I+1+1)+1) := by
  rw [every_eq p d (fun _ => j)]
  exact EF.everyConst j e hc

end Rank2.Online
