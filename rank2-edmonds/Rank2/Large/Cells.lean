import Rank2.Large.Order
import Rank2.Large.Side
import Mathlib.Data.Fintype.Basic

/-! Iteration of independent flow blocks at the addresses of a table.
Each read and each replacement contributes to the time bound. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large.Flow
open Run Finset
variable {I α K : Type} [Fintype I] [Online.Address I] [DecidableEq I] [Field K] [DecidableEq K]
  {h : K → ℕ} {A : Wire} {f : I → Flow A A α} {w H : ℕ}

def cells (f : I → Flow A A α) : List I → (I → α) →
    Flow (Table I A) (Table I A) (I → α)
  | [],z => .ret z
  | i::l,z => (cell i (f i)).bind fun a => cells f l (Function.update z i a)

omit [Online.Address I] in
theorem cells_spec {x y : I → A K} {z : I → α}
    (hf : ∀ i, Holds (f i) h (x i) (y i) (z i) w H) (l : List I) (hl : l.Nodup)
    (u : I → A K) (r : I → α)
    (hu : ∀ i ∈ l, u i = x i) (hv : ∀ i ∉ l, u i = y i) (hr : ∀ i ∉ l, r i = z i) :
    Holds (cells f l r) h u y z (l.length*(w+4)) H := by
  induction l generalizing u r with
  | nil =>
    have he : u = y := funext fun i => hv i (by simp)
    have he' : r = z := funext fun i => hr i (by simp)
    rw [cells,he,he']
    exact Holds.weaken (ret_spec _ _ _) (Nat.zero_le _) (Nat.zero_le _)
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    have hh := hf i
    rw [← hu i List.mem_cons_self] at hh
    have ht := ih hl (Function.update u i (y i)) (Function.update r i (z i))
      (fun j hj => by
        rw [Function.update_of_ne (show j ≠ i from fun h => hi (h ▸ hj))]
        exact hu j (List.mem_cons_of_mem _ hj))
      (fun j hj => by
        by_cases h : j = i
        · subst j; simp
        · rw [Function.update_of_ne h]; exact hv j (by simp [h,hj]))
      (fun j hj => by
        by_cases h : j = i
        · subst j; simp
        · rw [Function.update_of_ne h]; exact hr j (by simp [h,hj]))
    rw [cells,List.length_cons,Nat.succ_mul]
    exact Holds.weaken (Holds.bind hh.cell ht) (by omega) (by omega)

def each (f : I → Flow A A α) (r : I → α) := cells f (Online.ordered univ) r

theorem each_spec {x : I → A K} {P : I → A K → α → Prop}
    (hf : ∀ i, ∃ y z, P i y z ∧ Holds (f i) h (x i) y z w H)
    (r : I → α) :
    ∃ y z, (∀ i, P i (y i) (z i)) ∧
      Holds (each f r) h x y z (Fintype.card I*(w+4)) H := by
  choose y z hp hm using hf
  refine ⟨y,z,hp,?_⟩
  have ht := cells_spec hm (Online.ordered univ) (Online.nodup_ordered _) x r (fun _ _ => rfl)
    (fun i hi => False.elim (hi (by simp))) (fun i hi => False.elim (hi (by simp)))
  simpa only [each,Online.length_ordered,card_univ] using ht

end Rank2.Large.Flow
