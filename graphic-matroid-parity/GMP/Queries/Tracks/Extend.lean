import GMP.Queries.Tracks.Pairs
import GMP.Queries.Channels.Swaps

/-!
# Transport of the query identity

The scalar at a rank beyond the tour is the scalar at its last
position. Thus private channel names and tour positions can have a
single declared range even if their natural domains are different.
-/

namespace GMP.Queries.Channels

open Anchor (Item Cuts Respects)
open Keys (Bit)

variable {R : Type} {c L M : ℕ} {D U : Cuts} {x y : R → List ℕ} {ys zs : List ℕ}
  {P : Item R → Prop} {r : R → Bit}

theorem contact_perm {xs us : List ℕ} (a : xs.Perm us) (b : ys.Perm zs) :
    contacts xs ys = contacts us zs := by
  have same : Tour.test false id xs = Tour.test false id us := by
    funext i
    exact (a.map _).sum_eq
  unfold contacts Tour.query
  rw [same]
  exact (b.map _).sum_eq

theorem Lift.perm (a : Lift D c L x ys P r)
    (e : ∀ i, P (c,i) → (y i).Perm (x i)) (b : zs.Perm ys) :
    Lift D c L y zs P r := by
  obtain ⟨f,flat,hit⟩ := a
  refine ⟨f,flat,?_⟩
  intro i hi
  rw [hit _ hi,contact_perm (e _ hi) b]
  exact congrArg (_ + ·) ((e _ hi).symm.map f).sum_eq

theorem restrict {i j : ℕ} (h : Respects D c i j) (k : ℕ) :
    Respects D c (min i k) (min j k) := by
  intro x hx
  have := h x hx
  omega

theorem Lift.extend (a : Lift D c L x ys P r)
    (valid : ∀ i, P (c,i) → ∀ j ∈ x i, j < L)
    (sub : ∀ j, D c j → U c j) (M : ℕ) :
    Lift U c M x ys P r := by
  obtain ⟨f,flat,hit⟩ := a
  refine ⟨fun j => f (min j (L-1)),?_,?_⟩
  · intro i _ j _ h
    by_cases e : L = 0
    · simp [e]
    exact flat _ (by omega) _ (by omega) (restrict (fun q hq => h q (sub _ hq)) _)
  · intro i hi
    rw [hit _ hi]
    congr 1
    apply congrArg List.sum
    exact List.map_congr_left fun k hk => congrArg f (min_eq_left
      (show k ≤ L-1 by have := valid _ hi k hk; omega)).symm

theorem Lift.static (a : ∀ i, P (c,i) → r i = contacts (x i) ys) :
    Lift D c L x ys P r := by
  refine ⟨fun _ => 0,fun _ _ _ _ _ => rfl,?_⟩
  intro i hi
  simp [a _ hi,sumOn]

end GMP.Queries.Channels
