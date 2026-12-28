import GMP.Locality.Vector

/-!
# Reindexing pays for every distinct moved source position

Extending a support by one destination index exposes a copy
from a different source position. This argument also applies to
rows that contain their own arrays.
-/

namespace GMP.Execution.Locality

open Ownership

variable {F X : Type}

private def height : {X : Type} → Layout F X → ℕ
  | _, .unit | _, .index | _, .bit | _, .field | _, .sparse => 0
  | _, .pair a b => height a + height b + 1
  | _, .table a => height a + 1

private def below (d : ℕ) : Visible F := fun _ a => height a < d

private theorem fully {s : Finset ℕ} {d : ℕ} (a : Layout F X) (small : height a ≤ d)
    (u v : X) (h : Agree (below d) s a u v) : u = v := by
  induction a with
  | pair a b left right =>
    simp only [height] at small
    exact Prod.ext (left (by omega) _ _ h.left) (right (by omega) _ _ h.right)
  | table a ih =>
    simp only [height] at small
    refine Array.ext h.size ?_
    intro i x y
    have showAll : below d _ a := by unfold below; omega
    exact ih (by omega) _ _ (h.2 i (.inr showAll) x y)
  | _ => exact h

private theorem inspect {s : Finset ℕ} {a : Layout F X} {u v : Array X}
    (h : Agree (below (height a)) s (.table a) u v)
    (j : ℕ) (see : j ∈ s) : u[j]? = v[j]? := by
  by_cases ok : j < u.size
  · have ok' := ok.trans_eq h.size
    rw [Array.getElem?_eq_getElem ok,Array.getElem?_eq_getElem ok']
    exact congrArg some (fully a le_rfl _ _ (h.get see ok ok'))
  have miss := Nat.le_of_not_lt ok
  rw [Array.getElem?_eq_none miss,Array.getElem?_eq_none (h.size.symm.trans_le miss)]

variable [Field F] [DecidableEq F] {a : Layout F X} {p : Code F (Array X) (Array X)}

/-- A support bound for an arbitrary gather map. Distinct source
positions that appear at other destinations each require a load.
A source used only at its own position may stay in place. -/
theorem gather [Nontrivial X] (typed : Typed p (.table a) (.table a))
    {n m : ℕ} (f : Fin m → Fin n)
    (spec : ∀ y : Array X, y.size = n → ∀ j : Fin m, (p.eval y).1[j.val]? = y[(f j).val]?)
    (x : Array X) (size : x.size = n) :
    ((Finset.univ.filter (fun j : Fin m => (f j).val ≠ j.val)).image
      (fun j => (f j).val)).card ≤ (p.eval x).2.count .load := by
  obtain ⟨s,small,ok⟩ := program (below (height a)) typed x
  refine (Finset.card_le_card ?_).trans small
  intro i hi
  obtain ⟨j,active,rfl⟩ := Finset.mem_image.mp hi
  have moved := (Finset.mem_filter.mp active).2
  by_contra miss
  have outside : (f j).val ∉ insert j.val s := by simp [moved,miss]
  have ix : (f j).val < x.size := (f j).isLt.trans_eq size.symm
  obtain ⟨v,different⟩ := exists_ne x[(f j).val]
  let y := x.set (f j).val v ix
  have same : x.size = y.size := by simp [y]
  have hide : ¬ below (height a) _ a := Nat.lt_irrefl _
  have agree := rows hide same (unchanged ix v outside)
  have out := (ok _ (Finset.subset_insert _ _) _ agree).1
  have cell := inspect out j.val (Finset.mem_insert_self ..)
  rw [spec x size,spec y (same.symm.trans size)] at cell
  unfold y at cell
  rw [Array.getElem?_eq_getElem ix,Array.getElem?_set_self ix] at cell
  exact different (Option.some.inj cell).symm

end GMP.Execution.Locality
