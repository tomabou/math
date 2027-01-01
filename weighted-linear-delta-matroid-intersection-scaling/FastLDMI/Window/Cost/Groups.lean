import FastLDMI.Window.Relay.Choose

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open DTree Arms.Dag MM Blocking.Emit Star Scan
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {κ : ℕ}
  {i j : V} {l : List V} {n k m : ℕ} {q : V → ℤ} {c : ℤ}
  {s t : State V K} {D : Data V K} {M : Model D} {p : Keys V}
  {a : Option V} {P R : Finset V} {e : Bank V K}
variable {Q : Agenda V} {d : Desk V K} {A B : ℕ}
variable {E : Data V K} {F : Roster V K} {r : V → V} {z : Trace V}
  {f : V → K} {g : V → ℕ} {T : V → Finset V}
variable [DecidableEq K] {C : Clerk V K} {u : Marks V}
variable {y y₁ : Notebook V K}
variable {h : V} {o : Option (Option V)}
variable {w : V → Record V} {keep : V → Bool} {b₀ : Record V}

namespace Cost

/-! # Counting restarts and notifications by changes of state -/

theorem regroup (v : s.Valid M) (x : s.Next D (some t))
    (l : s.tag i = s.tag j) : t.tag i = t.tag j := by
  cases x with
  | wake _ e => exact (v.wake_tag e).mpr l
  | resolve =>
    simp only [State.resolve,State.up,State.merge,State.join]
    split_ifs <;> simp [l] <;> grind
  | commit => exact l

theorem evolution (v : s.Valid M) (x : Evolve D s t) :
    t.Valid M ∧ ∀ i j, s.tag i = s.tag j → t.tag i = t.tag j := by
  induction x with
  | refl => exact ⟨v,fun _ _ h => h⟩
  | tail _ y h => exact ⟨(h.1.advance y).1,fun _ _ u => regroup h.1 y (h.2 _ _ u)⟩

theorem reduced (v : s.Valid M) (x : Evolve D s t) :
    t.groups.card ≤ s.groups.card := by
  have u : t.groups ⊆ s.groups.image t.tag := by
    intro a m
    obtain ⟨i,_,rfl⟩ := mem_image.mp m
    exact mem_image.mpr ⟨s.tag i,mem_image_of_mem _ (mem_univ _),
      (evolution v x).2 _ _ (v.shape.fix _)⟩
  exact (card_le_card u).trans card_image_le

omit [DecidableEq K] [DecidableEq V] in
theorem todo (s : State V K) : s.todo.card + size s = Fintype.card V := by
  have u := card_filter_add_card_filter_not (s := univ) (fun i => s.stamp i = 0)
  rw [card_univ] at u
  simp only [size,State.todo,Nat.pos_iff_ne_zero]
  exact u

omit [DecidableEq K] in
theorem limits (s : State V K) :
    s.fuel + s.asleep.card ≤ 4*Fintype.card V ∧ s.groups.card ≤ Fintype.card V := by
  have x := todo s
  have y := card_le_univ s.asleep
  have w := card_le_univ s.groups
  rw [State.fuel]
  omega

def mergers (D : Data V K) (t : State V K) :=
  (Scan.initial D).groups.card - t.groups.card

end Cost

end
end FastLDMI.Gliding
