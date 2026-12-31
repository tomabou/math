import Rank2.Large.Order
import Rank2.Large.Cells
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! A sweep with a shared read-only environment and different
work bounds per entry. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large.Flow
open Run Finset Code
variable {I α K : Type} [Fintype I] [Online.Address I] [DecidableEq I] [Field K] [DecidableEq K]
  {h : K → ℕ} {A W : Wire} {f : I → Flow (Both A W) (Both A W) α}
  {p : Flow (Both A W) (Both A W) α} {w H : ℕ}
  {x y : I → A K} {d : W K} {z : I → α}

def shared (i : I) (p : Flow (Both A W) (Both A W) α) :
    Flow (Both (Table I A) W) (Both (Table I A) W) α :=
  p.withData (.pair (.atIdx .fst i) .snd) fun _ =>
    .pair (.write (.seq .fst .fst) (.addr i) (.seq .snd .fst)) (.seq .snd .snd)

omit [Online.Address I] in
theorem Holds.shared {i : I} {v : A K} {a : α}
    (hp : Holds p h (x i,d) (v,d) a w H) :
    Holds (Flow.shared i p) h (x,d) (Function.update x i v,d) a (w+4) H := by
  have hf : Meets ((Code.pair (.atIdx .fst i) .snd :
      Code (Both (Table I A) W) (Both A W)).run h (x,d)) (x i,d) 2 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  exact (hp.withData (g := fun _ =>
    .pair (.write (.seq .fst .fst) (.addr i) (.seq .snd .fst)) (.seq .snd .snd)) hf
    (k := 2) (c := 0) (z := (Function.update x i v,d)) ⟨rfl,le_rfl,le_rfl⟩).weaken
    (w' := w+4) (b' := H) (by omega) (by omega)

def across (f : I → Flow (Both A W) (Both A W) α) :
    List I → (I → α) → Flow (Both (Table I A) W) (Both (Table I A) W) (I → α)
  | [],z => .ret z
  | i::l,z => (shared i (f i)).bind fun a => across f l (Function.update z i a)

omit [Online.Address I] in
theorem across_ok {t : I → ℕ}
    (hf : ∀ i, Holds (f i) h (x i,d) (y i,d) (z i) (t i) H)
    (l : List I) (hl : l.Nodup) (u : I → A K) (r : I → α)
    (hu : ∀ i ∈ l, u i = x i) (hv : ∀ i ∉ l, u i = y i) (hr : ∀ i ∉ l, r i = z i) :
    Holds (across f l r) h (u,d) (y,d) z (∑ i ∈ l.toFinset, (t i + 4)) H := by
  induction l generalizing u r with
  | nil =>
    have he : u = y := funext fun i => hv i (by simp)
    have he' : r = z := funext fun i => hr i (by simp)
    rw [across,he,he']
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
    rw [across,List.toFinset_cons,sum_insert (by simpa)]
    exact Holds.weaken (Holds.bind hh.shared ht) le_rfl (by omega)

def many (f : I → Flow (Both A W) (Both A W) α) (r : I → α) := across f (Online.ordered univ) r

theorem many_ok {t : I → ℕ} (r : I → α)
    (hf : ∀ i, Holds (f i) h (x i,d) (y i,d) (z i) (t i) H) :
    Holds (many f r) h (x,d) (y,d) z (∑ i, (t i + 4)) H := by
  have hh := across_ok hf (Online.ordered univ) (Online.nodup_ordered _) x r (fun _ _ => rfl)
    (fun i hi => False.elim (hi (by simp))) (fun i hi => False.elim (hi (by simp)))
  simpa only [many,Online.ordered_toFinset] using hh

end Rank2.Large.Flow
