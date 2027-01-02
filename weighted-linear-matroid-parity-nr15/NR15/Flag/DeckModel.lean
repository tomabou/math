import NR15.Flag.DeckDomain

/-! Sparse records recover the ledger grades, prices and rankings
exactly, including at the blank slot of each star. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Deck
open NR53 NR15.Run Finset NR15.Root.DNS Numerical
open scoped Classical
variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {L : Type} [DecidableEq L] {N n j : ℕ}
    {ι : Type} {T : ι → ℝ}

variable {d : I → Ledger F N L} {x : Input} {s p : I → ℤ} {f : I → ℕ} {e : Cells d → ℕ}
    (h : Source d s p f e x)
namespace Source
include h


theorem values (i : Cells d) :
    item ((x,f i.1),offset d i.1 i.2) = payload d x s p f e i := by
  rcases i with ⟨i,_|j⟩
  · change (((row x (f i)).1.2.1,(row x (f i)).1.1), (0,(row x (f i)).1.2.2), 0) = _
    rw [h.color i,h.hub i,h.price i]
    rfl
  have c : decide ((d i).tint j = 1) = Bundle.black (row x (f i)).2 j.val := by
    rw [(h.stores i).color]
    simp [TF.tone]
  change ((Bundle.black (row x (f i)).2 j.val,(row x (f i)).1.1),
      (width (x,f i) - (j.val+1),Bundle.price (row x (f i)).2 j.val),
      Bundle.token (row x (f i)).2 j.val) = _
  rw [← c,h.hub i,h.row_size,Nat.add_sub_add_right,← (h.stores i).price]
  rfl

theorem describes : Flatten.Describes x Prod.fst width address item f (offset d) e
    (payload d x s p f e) := by
  refine ⟨h.domain,h.unique,?_,h.values⟩
  rintro ⟨i,_|j⟩
  · exact h.hub i
  exact h.names i j

theorem records : Stack.Lists (index x).1 (NR15.Root.DNS.names e) := h.describes.entries

theorem data (i : Cells d) : (index x).2 (e i) = payload d x s p f e i :=
  h.describes.lookup _

end Source
end NR15.Flag.Ordered.Deck

