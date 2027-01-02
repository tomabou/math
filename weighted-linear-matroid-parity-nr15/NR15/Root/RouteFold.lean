import NR15.Root.Route

/-! Preservation of the search invariant under top-pair contraction. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.DNS.Trail
open NR53 NR15.Run NR15.Run.Forest Finset
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {L : I → H} {S : Finset I} {e : I → ℕ}
  {t : Trial K L} {k l u m : ℕ} {r : Mem ℕ}
  {s : Trail} {x : Desk}

theorem Endpoints.below (p : Endpoints s k l) (c : Clean e r s) (v : u < s.1.1-2) :
    On e (redirect r l k) (s.fold k) S u ↔ On e r s S u := by
  unfold On
  rw [fold_low _ _ v,apart _ _ (p.earlier c v) (p.symm.earlier c v)]

theorem Endpoints.both (p : Endpoints s k l) :
    Takes e (redirect r l k) (s.fold k) S ↔ Takes e r s S ∧ Takes e r s.down S := by
  unfold Takes
  rw [fold_top,fib_union,union_subset_iff]
  rcases p with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rfl
  exact and_comm

theorem Route.fold (h : Route t e r s) (p : Endpoints s k l) (c : Clean e r s) :
    Route t e (redirect r l k) (s.fold k) := by
  intro S z j n i w d
  rw [fold_len] at n
  by_cases g : i = j
  · exact g ▸ d
  have a := (p.below c (by omega : i < s.1.1-2)).mp d
  rcases lt_or_eq_of_le (by omega : j ≤ s.1.1-2) with b|b
  · exact (p.below c b).mpr (h _ z _ (by omega) _ w a)
  rw [show j = (s.fold k).1.1-1 by rw [fold_len]; omega]
  exact (p.both).mpr ⟨h.last z (by omega) a,h _ z (s.1.1-1-1) (by omega) _ (by omega) a⟩

def next (s : Trail) (m : ℕ) := if m < s.1.1-1 then m else 0

theorem Pending.fold (h : Pending t e r s m) (p : Endpoints s k l) (c : Clean e r s) :
    Pending t e (redirect r l k) (s.fold k) (next s m) := by
  unfold next
  split
  next u =>
    intro d
    refine ⟨by rw [fold_len]; omega,?_⟩
    intro S z w
    exact (p.below c (by omega : m-1 < s.1.1-2)).mpr ((h d).2 S z (p.both.mp w).1)
  exact inactive t e (redirect r l k) (s.fold k)

def Intact (x : Desk) (s : Trail) :=
  ∀ i, i+1 < s.1.1 → (x.2 (s.1.2 i)).1 = true

theorem Intact.zero (x : Desk) : Intact x fresh := by
  intro i n
  exact (Nat.not_lt_zero _ n).elim

theorem Intact.edit (h : Intact x s) (c : Clean e r s) (y : Cell) :
    Intact (Desk.edit x s.1.top y) s := by
  intro i a
  have g := c.neq (k:=i) (l:=s.1.1-1) (by omega) (by omega) (by omega)
  simpa [Desk.edit,Stack.top,store_other _ _ g] using h i a

theorem Intact.up (h : Intact x s) (g : 0 < s.1.1 → (x.2 s.1.top).1 = true)
    (k : ℕ) : Intact x (s.up k) := by
  intro i a
  rw [up_len] at a
  rw [up_low _ _ (by omega)]
  by_cases u : i+1 < s.1.1
  · exact h _ u
  rw [show i = s.1.1-1 by omega]
  exact g (by omega)

theorem Intact.down (h : Intact x s) : Intact x s.down := by
  intro i a
  rw [down_len] at a
  exact h i (by omega)

theorem Intact.weld (h : Intact x s) (c : Clean e r s) (p : Endpoints s k l)
    (g : Report) : Intact (Desk.weld x k l g) (s.fold k) := by
  intro i a
  rw [fold_len] at a
  have d : i < s.1.1-2 := by omega
  rw [fold_low _ _ d]
  simpa [Desk.weld,store_other _ _ (p.earlier c d)] using h i (by omega)

end NR15.Root.DNS.Trail
