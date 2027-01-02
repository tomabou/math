import NR15.Tier.FaceMatrix
import NR15.Tier.CollectCost

/-! Convert ordinary flip IDs to auxiliary O3 pair IDs by visiting
only the black rows and the input IDs. The final list is compact. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier
open NR53 Finset NR15.Tier.Stream

namespace Sparse

def compressed (N : ℕ) (L : Ids) : Ids :=
  let v := add N nil L
  (v.1.1,v.1.2.1)

theorem compress_valid (N : ℕ) (L : Ids) :
    touched N (compressed N L) = touched N L ∧ (compressed N L).1 = (touched N L).card := by
  have h := (nil_valid N).add L
  have w : support N (add N nil L) = touched N L := by rw [add_support,nil_support,empty_union]
  rw [← w]
  refine ⟨?_,h.size⟩
  ext j
  rw [mem_touch,support,mem_ids]
  constructor
  · rintro ⟨i,b,r⟩
    exact (show _ from congrArg (add N nil L).2 r.symm).trans (h.lower _ b).2.1
  intro e
  obtain ⟨p,u⟩ := h.upper _ j.isLt e
  exact ⟨_,p,u⟩

def paper (r p : ℕ) (m : Mem Bool) (L : Ids) : Ids :=
  (r+L.1,tab 0 (r+L.1) fun i => if i < r then (if m (i/2) then r+p else i) else r+L.2 (i-r))

def written (r p : ℕ) (L : Ids) := paper r p (tabulate p L) L

def page (r p : ℕ) (L : Ids) := compressed (r+p) (written r p L)

theorem page_left {r p : ℕ} (L : Ids) (j : Fin (r+p)) (lt : j.val < r) :
    j ∈ touched (r+p) (page r p L) ↔ tabulate p L (j.val/2) ≠ true := by
  rw [page,(compress_valid _ _).1,mem_touch]
  change (∃ i, i < r+L.1 ∧ (paper r p (tabulate p L) L).2 i = j.val) ↔ _
  constructor
  · rintro ⟨i,h,e⟩
    dsimp only [paper] at e
    rw [tab_in _ _ h] at e
    split_ifs at e with a b <;> first | omega | rwa [← e]
  intro b
  refine ⟨j.val,by omega,?_⟩
  dsimp only [paper]
  rw [tab_in _ _ (show j.val < r+L.1 by omega),ite_eq_left lt,ite_eq_right b]

theorem page_right {r p : ℕ} (L : Ids) (j : Fin (r+p)) (u : Fin p) (eq : j.val = r+u.val) :
    j ∈ touched (r+p) (page r p L) ↔ u ∈ touched p L := by
  rw [page,(compress_valid _ _).1,mem_touch,mem_touch]
  change (∃ i, i < r+L.1 ∧ (paper r p (tabulate p L) L).2 i = j.val) ↔ _
  constructor
  · rintro ⟨i,h,e⟩
    dsimp only [paper] at e
    rw [tab_in _ _ h] at e
    split_ifs at e <;> first | omega | exact ⟨i-r,by omega,by omega⟩
  rintro ⟨i,t,b⟩
  refine ⟨r+i,by omega,?_⟩
  dsimp only [paper]
  rw [tab_in _ _ (show r+i < r+L.1 by omega),ite_eq_right (by omega : ¬r+i<r)]
  simp [b,eq]

end Sparse
end NR15.Tier
