import NR15.Line.Cache

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.WP
open NR53 NR15.Run NR15.DP Finset
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X Y Z : Type}
  {R V S P Q D E H U : Finset ℕ} {A : Columns F}
  {a b c d v w : Col F} {i j k l m n : ℕ} {x y t : F}
  {h u : ℕ} {s r : ℕ → ℕ} {γ χ : ℕ → Bool} {β η : Bool}


open Run.Flow Atlas
variable {B : ℕ} {chan : Channel F Z} {conf : Source.Params} {z z' : Z}
  {p q o : Atlas R V A} {root : ℕ} {r₀ r₁ : Reply F} {L W : List (Action F)}
  {act₀ : Action F} {x₁ x₂ : Head F} {pair : Duo F}
variable {T : Caps} {C : Cut V R A}
variable {mn mx k' i' j' : ℕ} {rows : Rows} {d₀ : Heap} {ref₀ ref₁ : Ref F}
  {v₀ : Vector F} {μ : Span} {sens : Sensor F X} {base : X}

open Back
namespace Line
variable {M : Model R V A} {D₀ D₁ D₂ : Level M} {o₁ o₂ : Atlas R V A}
  {s₀ s₁ : Front.State F X} {f₀ f₁ f₂ : Film F}

variable {a₀ a₁ a₂ : Log F}
variable {box : Station D₀ Z Y} {u₀ u₁ u₂ : Y}
variable {J : Zone D₀ X} {g : Front.Book R V A sens} {idx idx₁ idx₂ : Index F}

structure History (J : Zone D₀ X) (p q : Atlas R V A) (l r : Log F) : Prop where
  boundary : Seal J.top.start p q
  grows : l.Rises r
  saved : ∀ {x a}, Saved J p l x a → Saved J q r x a

namespace History
theorem next (e : History J p q a₀ a₁) : p.Next q := e.boundary.next
theorem trans (e : History J p q a₀ a₁) (t : History J q o a₁ a₂) :
    History J p o a₀ a₂ := ⟨e.boundary.trans t.boundary,e.grows.trans t.grows,fun y => t.saved (e.saved y)⟩

theorem only (e : Seal J.top.start p q) : History J p q a₀ a₀ :=
  ⟨e,.refl _,fun t => t.later e.next⟩
theorem refl : History J p p a₀ a₀ := only (.refl ..)

theorem dispatch (e : Seal D₀.start p q) (t : Pending J p a₀ f₀ a)
    (u : Pending J p a₀ f₁ b) :
    History J p q a₀ (a₀.send D₀ (J.head f₀) (J.head f₁)) := by
  refine ⟨e.up J.gap,.send ..,?_⟩
  intro x c s
  have m := s.matchLog.push (x₁:=J.head f₀) (fun v => t.fixed s v) D₀
  have r := m.push (x₁:=J.head f₁) (fun v => u.fixed s v) D₀
  exact ⟨{s.next e.next with matchLog := r},s.keep.later e.next (.send ..)⟩
end History

theorem Pending.dispatched (e : Pending J p a₀ f₀ a) (t : Pending J p a₀ f₁ b)
    (u : idOf f₀ ≠ idOf f₁) (h : p.Next q) :
    Saved J q (a₀.send D₀ (J.head f₀) (J.head f₁)) f₁ b ∧
      Saved J q (a₀.send D₀ (J.head f₀) (J.head f₁)) f₀ a := by
  have y := t.matchLog.push (x₁:=J.head f₀) (fun v => (u v).elim) D₀
  have x := e.matchLog.push (x₁:=J.head f₀) (fun _ => rfl) D₀
  refine ⟨⟨{t.next h with matchLog := y.push (x₁:=J.head f₁) (fun _ => rfl) D₀},?_⟩,
    ⟨{e.next h with matchLog := x.push (x₁:=J.head f₁) (fun v => (u v.symm).elim) D₀},?_⟩⟩
  · rcases lt_or_ge (idOf f₁) D₀.cut with z|z
    · exact .inl z
    exact .inr (.inl ((Log.pushed ..).mpr (.inr ⟨rfl,z⟩)))
  rcases lt_or_ge (idOf f₀) D₀.cut with z|z
  · exact .inl z
  exact .inr (.inl ((Log.pushed ..).mpr (.inl ((Log.pushed ..).mpr (.inr ⟨rfl,z⟩)))))

def Stocked (J : Zone D₀ X) (g : Front.Book R V A sens) (l : Log F)
    (p : Atlas R V A) (i : ℕ) (f : Film F) :=
  i ∈ g.domain ∧ idOf f ∈ g.domain ∧ p.key (g.tag i) = p.key (key f) ∧ ∃ a, Saved J p l f a

structure Directory (J : Zone D₀ X) (g : Front.Book R V A sens) (l : Log F)
    (p : Atlas R V A) (r : Index F) : Prop where
  sent : Assigned J.cfg g r p
  kept : ∀ i, active r i = true → Stocked J g l p i (anchor r i)

theorem Directory.advance (e : Directory J g a₀ p idx) (v : History J p q a₀ a₁) :
    Directory J g a₁ q idx := by
  refine ⟨e.sent.later v.next,?_⟩
  intro i h
  obtain ⟨x,y,z,a,t⟩ := e.kept i h
  exact ⟨x,y,v.next.link z,a,v.saved t⟩

theorem Directory.record (e : Directory J g a₀ p idx) (s : Stocked J g a₀ p i f₀) :
    Directory J g a₀ p (Back.record idx i f₀) := by
  refine ⟨e.sent.put ..,?_⟩
  intro j h
  dsimp only [active,Back.record,anchor] at *
  rcases eq_or_ne j i with rfl|r
  · rw [store_same];exact s
  rw [store_other _ _ r] at h ⊢
  exact e.kept j h

end Line
end NR15.WP
