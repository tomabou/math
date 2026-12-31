import Rank2.Retain.Response

/-! Accumulate the rank inequalities and the cost of maintaining both
comparison indexes. -/

set_option autoImplicit false
noncomputable section
namespace Rank2.Local
open Matrix Transfer Pencil Reach Run Polynomial
open Internal (Supported Mid)
variable {m d w : ℕ} {K I J : Type} [Field K]
variable {F : Type} [Field F] {A : Matrix I (Line m) K} {B : Mid m K} {D : Matrix (Line m) J K}
    {x y : Fin m → K} {P Q S U : Finset (Fin m)} {i j : Fin m}
    {v u a b : Line m → K} {e r : Line m} {c : K} {n k p q : ℕ}
local notation "T" => Line m

open History
variable {α β γ : Fin 2} {g : Gauge K} {h h' : ℕ} {l l' : Log m K} {H : Flat m K}
  {C : Route m} {t : Eqn m K} {o : Policy m} {U₀ : Cover m}
open Finset
open scoped Classical
variable {s : Shelf m k} {f f' : Jobs m}
variable {E E' : Finset (Line m)} {G : Area m} {φ : K →+* F} {uF : Line m → F}

def credit (l : Log m K) := reserve l + (m-l.flat.toRoute.dead.card)

def alterations (l l' : Log m K) (f : Jobs m) :=
  (l'.page.stored \ l.page.stored).card +
  2*(l'.flat.toRoute.dead \ l.flat.toRoute.dead).card +
  (l'.page.active \ (l.page.active \ f.skip)).card +
  ((l.page.active \ f.skip) \ l'.page.active).card

theorem Clean.credit_le (hl : Clean g h B D l) : credit l ≤ 7*m := by
  unfold credit
  have := hl.reserve_le
  omega

theorem Jobs.Valid.changes (hf : f.Valid k B D l) (hl : Clean g h B D l)
    (hl' : Clean g h' B D l') (hd : Dropped l l') (hh : ∀ w ∈ f.requests, Hears B D w l') :
    alterations l l' f + 2*credit l' ≤ 2*credit l := by
  have h₁ := card_le_card (hl.created hl' hd)
  have h₂ := hl.added hl' hd
  have h₃ := card_sdiff_add_card_inter l.page.active l'.page.active
  have h₄ := card_sdiff_add_card_inter l'.page.active l.page.active
  rw [inter_comm] at h₄
  have h₅ := (card_le_card (show l'.page.active \ (l.page.active \ f.skip) ⊆
      (l'.page.active \ l.page.active) ∪ f.skip from by
    intro e he; simp only [mem_sdiff,mem_union] at *; tauto)).trans (card_union_le ..)
  have h₆ := card_le_card (sdiff_subset_sdiff (sdiff_subset
    (s:=l.page.active) (t:=f.skip)) (Subset.refl l'.page.active))
  have h₇ := card_sdiff_add_card_eq_card (hl.more_dead hl' hd)
  have h₈ : l'.flat.toRoute.dead.card ≤ m := by simpa using l'.flat.toRoute.dead.card_le_univ
  have h₉ := hf.balance hl hl' hd hh
  have h₁₀ := hf.2.2.1
  unfold alterations credit reserve at *
  omega

variable [Fintype I] [Fintype J]

def Progress (k : ℕ) (A : Matrix I T K) (B : Mid m K) (D : Matrix T J K)
    (n : ℕ) (l : Log m K) :=
  Large.response A B D univ * n + 5*reserve l ≤ 2*(m/k^2)*n + 30*m

omit [Fintype I] in
theorem start_progress (hl : Clean g h B D l) (k : ℕ) (A : Matrix I T K) :
    Progress k A B D 0 l := by
  have := hl.reserve_le
  unfold Progress
  simp only [Nat.mul_zero,Nat.zero_add]
  omega

theorem Progress.next (hp : Progress k A B D n l)
    (hl : Clean g h B D l) (ha : ∀ i, l.flat.In (A.row i))
    (ht : Tight k B D l f) (hf : f.Valid k B D l)
    (hl' : Clean g h' B D l') (hd : Dropped l l') (hh : ∀ w ∈ f.requests, Hears B D w l') :
    Progress k A B D (n+1) l' := by
  have := ht.bound hl ha hf
  have := hf.balance hl hl' hd hh
  unfold Progress at *
  rw [Nat.mul_succ,Nat.mul_succ]
  omega

omit [Fintype I] in
theorem Progress.finish (hp : Progress k A B D (k^2) l) :
    Large.response A B D univ*k^2 ≤ 32*m := by
  have := Nat.div_mul_le_self m (k^2)
  unfold Progress at hp
  rw [Nat.mul_assoc] at hp
  omega

end Rank2.Local

