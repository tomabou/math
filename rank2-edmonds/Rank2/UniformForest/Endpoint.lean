import Rank2.UniformForest.Assured
import Rank2.UniformForest.Road
import Rank2.Forest.Recover

/-! Form the region of all exterior tests by writing their two endpoints.
Each write sets a bit, so repeated endpoint indices are harmless. -/
set_option autoImplicit false
namespace Rank2.UniformForest
open UniformDense (Post Same tick pass fill fillW fill_ok)
variable {α β : Type} {n m p q k t w b u : ℕ}


open Forest Online Circuit
namespace Exterior

variable {I : Type} {σ : I ↪ Fin m} {e : I → StripTest m p}

abbrev Tags (m p : ℕ) := Vector (Option (StripTest m p)) m

structure Packed (σ : I ↪ Fin m) (e : I → StripTest m p) (x : Tags m p) : Prop where
  atRoot : ∀ i, x.get (σ i) = some (e i)
  absent : ∀ i, i ∉ Set.range σ → x.get i = none

variable {x : Tags m p}

theorem Packed.occupies (hx : Packed σ e x) :
    Jobs.Occupies σ (fun i => (x.get i).isSome) := by
  intro i
  by_cases h : i ∈ Set.range σ
  · obtain ⟨j,rfl⟩ := h
    exact iff_of_true (by simp [hx.atRoot]) ⟨j,rfl⟩
  · simp [h,hx.absent i h]

abbrev Flags (m : ℕ) := Slots.Owners m 1

def touch (t : Option (StripTest m p)) (s : Flags m) :=
  match t with
  | none => s
  | some v => (s.set v.i.val (some 0) v.i.isLt).set v.j.val (some 0) v.j.isLt

def Hit (t : Option (StripTest m p)) (u : Fin m) :=
  ∃ v, t = some v ∧ (u = v.i ∨ u = v.j)

theorem touch_ok (t : Option (StripTest m p)) (s : Flags m) (u : Fin m) :
    (touch t s).get u = some 0 ↔ s.get u = some 0 ∨ Hit t u := by
  cases t with
  | none => simp [touch,Hit]
  | some v =>
    unfold touch
    rw [get_write,get_write]
    by_cases hi : v.i=u <;> by_cases hj : v.j=u <;>
      simp [hi,hj,Hit]
    grind

def mark (x : Tags m p) : Run (Flags m) :=
  pass (clear m none) (sweep fun i z => .step (touch (x.get i) z) 24)

theorem marked (x : Tags m p) :
    Post (mark x) (39*m+18) 0 (fun y =>
      ∀ i, y.get i = some 0 ↔ ∃ j, Hit (x.get j) i) := by
  let P : ℕ → Flags m → Prop := fun k y =>
    ∀ i, y.get i = some 0 ↔ ∃ j : Fin m, j.val < k ∧ Hit (x.get j) i
  have h₀ : Post (clear m none) (6*m+6) 0 (P 0) :=
    ⟨fun i => by rw [get_clear];simp,le_rfl,le_rfl⟩
  have h₁ : Post (mark x) (6*m+6+4+sweepW m 24) (max 0 0) (P m) := by
    refine h₀.pass (fun z hz => sweep_ok hz ?_)
    intro j a h
    refine ⟨fun i => ?_,le_rfl,le_rfl⟩
    simp only [Run.step,touch_ok]
    rw [h i]
    constructor
    · rintro (⟨k,hk,hi⟩|hi)
      · exact ⟨k,by omega,hi⟩
      · exact ⟨j,by omega,hi⟩
    · rintro ⟨k,hk,hi⟩
      by_cases he : k=j
      · exact .inr (he ▸ hi)
      · exact .inl ⟨k,by have : k.val ≠ j.val := mt Fin.ext he;omega,hi⟩
  simpa [P] using h₁.mono (w':=39*m+18) (by unfold sweepW;omega) le_rfl

end Exterior
end Rank2.UniformForest
