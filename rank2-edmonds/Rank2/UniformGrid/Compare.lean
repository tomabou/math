import Rank2.UniformGrid.Exact
import Rank2.UniformDense.Fill

/-! Stable support comparison in increasing coordinate order. Only
the first difference matters. Reading a tag, testing for zero, and
comparing the two activity bits are paid at each visited coordinate. -/
set_option autoImplicit false
namespace Rank2.UniformGrid
open Grid
open UniformDense (Post Same tick pass)

abbrev Tags (m : ℕ) := Vector Tag m
abbrev Pick (m : ℕ) := ℕ × Tags m

variable {m k r : ℕ}

theorem earlier_trans {x y z : Support m}
    (h : Support.Precedes x y) (u : Support.Precedes y z) : Support.Precedes x z := by
  intro i hi
  have he : ∀ j, j < i → x j = y j := by
    intro j
    induction j using WellFoundedLT.induction with
    | ind j ih =>
      intro hj
      apply le_antisymm (h _ (fun l hl => ih l hl (hl.trans hj)))
      refine (u _ (fun l hl => ?_)).trans_eq (hi j hj).symm
      exact (ih l hl (hl.trans hj)).symm.trans (hi l (hl.trans hj))
  exact (h _ he).trans (u _ (fun j hj => (he j hj).symm.trans (hi j hj)))

def Ahead (x y : Pick m) : Prop :=
  y.1 ≤ x.1 ∧ (y.1 = x.1 → Support.Precedes (active x.2.get) (active y.2.get))

theorem Ahead.refl (x : Pick m) : Ahead x x :=
  ⟨le_rfl, fun _ _ _ => le_rfl⟩

theorem Ahead.trans {x y z : Pick m} (h : Ahead x y) (u : Ahead y z) : Ahead x z := by
  refine ⟨u.1.trans h.1,fun e => ?_⟩
  have h₀ := h.1
  have h₁ := u.1
  exact earlier_trans (h.2 (by omega)) (u.2 (by omega))

/-- At most 24 units per position: stop test, address and load
twice, two comparisons to zero, branch, counter increments, next
call or decision. -/
def left (x y : Tags m) (k r : ℕ) (h : k+r=m) : Run Bool :=
  match r with
  | 0 => .step true 4
  | r+1 =>
    let i : Fin m := ⟨k,by omega⟩
    let a := decide (x.get i ≠ 0)
    let b := decide (y.get i ≠ 0)
    if a = b then tick 24 (left x y (k+1) r (by omega))
    else .step b 24
termination_by structural r

def From (k : ℕ) (s t : Support m) : Prop :=
  ∀ i : Fin m, k ≤ i.val → (∀ j : Fin m, k ≤ j.val → j < i → s j = t j) → s i ≤ t i

theorem From.agree {s t : Support m} (i : Fin m) (e : s i = t i)
    (h : From (i.val+1) s t) : From i.val s t := by
  intro j hj hh
  rcases hj.eq_or_lt with he|hl
  · exact (Fin.ext he ▸ e).le
  exact h _ hl (fun l h₀ h₁ => hh _ (by omega) h₁)

theorem From.differ {s t : Support m} (i : Fin m) (e : s i ≠ t i) (h : s i ≤ t i) :
    From i.val s t := by
  intro j hj hh
  rcases hj.eq_or_lt with he|hl
  · exact Fin.ext he ▸ h
  exact (e (hh _ le_rfl hl)).elim

theorem left_ok (x y : Tags m) (k r : ℕ) (h : k+r=m) :
    Post (left x y k r h) (24*r+4) 0
      (fun z => if z then From k (active x.get) (active y.get)
                    else From k (active y.get) (active x.get)) := by
  induction r generalizing k with
  | zero =>
    rw [left]
    exact ⟨by change From k _ _;intro i hi;omega,by decide,le_rfl⟩
  | succ r ih =>
    rw [left]
    let i : Fin m := ⟨k,by omega⟩
    split
    · next he =>
      have hp := (ih (k+1) (by omega)).tick 24
      apply (hp.mono (by omega) le_rfl).imp
      intro z hz
      split at hz
      · next h => rw [ite_eq_left h]; exact From.agree i he hz
      · next h => rw [ite_eq_right h]; exact From.agree i he.symm hz
    rename_i he
    refine ⟨?_,by change 24 ≤ _;omega,le_rfl⟩
    change if active y.get i then From k _ _ else From k _ _
    split
    · next h => exact From.differ i he (by simp [h])
    · next h => exact From.differ i (Ne.symm he) (by cases e : active y.get i <;> simp_all)

def better (x y : Pick m) : Run (Pick m) :=
  if x.1 < y.1 then .step y 8
  else if y.1 < x.1 then .step x 12
  else tick 14 <| pass (left x.2 y.2 0 m (Nat.zero_add m)) fun b =>
    .step (if b then x else y) 4

theorem better_ok (x y : Pick m) : Post (better x y) (24*m+26) 0
    (fun z => (z=x ∨ z=y) ∧ Ahead z x ∧ Ahead z y) := by
  unfold better
  split
  · next h =>
    exact ⟨⟨.inr rfl,⟨h.le,fun e => (h.ne e).elim⟩,Ahead.refl _⟩,by dsimp [Run.step];omega,le_rfl⟩
  split
  · next h =>
    exact ⟨⟨.inl rfl,Ahead.refl _,⟨h.le,fun e => (h.ne e).elim⟩⟩,by dsimp [Run.step];omega,le_rfl⟩
  have he : x.1 = y.1 := by omega
  have hh := left_ok x.2 y.2 0 m (Nat.zero_add m)
  apply Post.mono (w:=14+(24*m+4+4+4)) _ (by omega) le_rfl
  apply Post.tick
  apply hh.pass (b':=0)
  intro b hb
  split at hb
  · next h =>
    rw [ite_eq_left h]
    exact ⟨⟨.inl rfl,Ahead.refl _,⟨he.ge, fun _ i hi => hb i (Nat.zero_le _)
      (fun j _ hj => hi j hj)⟩⟩,le_rfl,le_rfl⟩
  · next h =>
    rw [ite_eq_right h]
    exact ⟨⟨.inr rfl,⟨he.le, fun _ i hi => hb i (Nat.zero_le _)
      (fun j _ hj => hi j hj)⟩,Ahead.refl _⟩,le_rfl,le_rfl⟩

end Rank2.UniformGrid
