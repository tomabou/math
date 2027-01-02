import NR15.Back.Sent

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

namespace Back
open Front (Book Fit Chief Query Step Sync)
variable {g : Book R V A sens} {s₀ s₁ s₂ : Front.State F X}
  {r₂ : Reply F} {test₀ : Measure.Answer F} {z₀ z₁ z₂ : Z × Hub F}
  {m₀ m₁ : Msg F} {base₀ : ℕ}
variable {f₀ f₁ f₂ : Film F}
variable {cfg₀ : Settings F X} {idx idx₁ idx₂ : Index F} {pin : Union.Pin} {ac : Request F} {sc : Scan F X}

theorem union_loss (e : Coarsens V s r) (x : i ∈ V) (y : j ∈ V)
    (u : s i ≠ s j) (a : r i = r j) :
    (V.image r).card < (V.image s).card := by
  let f (k : ℕ) := if h : k ∈ V.image s then r (mem_image.mp h).choose else 0
  have t (k : ℕ) (w : k ∈ V) : f (s k) = r k := by
    dsimp [f]
    rw [dite_eq_left (mem_image_of_mem _ w)]
    exact e _ (mem_image.mp (mem_image_of_mem s w)).choose_spec.1 _ w
      (mem_image.mp (mem_image_of_mem s w)).choose_spec.2
  rw [show V.image r = (V.image s).image f by
    rw [image_image];exact image_congr fun k w => (t _ w).symm]
  exact lt_of_le_of_ne card_image_le fun l => u (card_image_iff.mp l
    (mem_image_of_mem _ x) (mem_image_of_mem _ y) (by rw [t i x,t j y,a]))

theorem Assigned.falls (e : Assigned cfg₀ g idx p) (a : idOf f₀ ∈ g.domain)
    (b : idOf f₁ ∈ g.domain) (y : ¬same cfg₀.tall idx f₀ f₁) :
    quota cfg₀ g (publish cfg₀.tall idx f₀ f₁) < quota cfg₀ g idx := by
  have i := g.bound _ a
  have j := g.bound _ b
  refine union_loss ?_ (mem_range.mpr i) (mem_range.mpr j) y ?_
  · intro l h m t u
    exact (e.ok.identify i j (mem_range.mp h) (mem_range.mp t)).mpr (.inl u)
  exact (e.ok.identify i j i j).mpr (.inr ⟨.inl rfl,.inr rfl⟩)

theorem Assigned.budget (e : Assigned cfg₀ g idx p) (a : idOf f₀ ∈ g.domain)
    (b : idOf f₁ ∈ g.domain) :
    quota cfg₀ g (publish cfg₀.tall idx f₀ f₁) ≤ quota cfg₀ g idx := by
  by_cases w : same cfg₀.tall idx f₀ f₁
  · apply le_of_eq
    unfold quota
    congr 1
    apply image_congr
    intro k h
    rw [publish]
    dsimp only
    rw [e.ok.effect (g.bound _ a) (g.bound _ b) (mem_range.mp h)]
    exact congrFun (ite_eq_left w) _
  exact (e.falls a b w).le

theorem Assigned.joined (e : Assigned cfg₀ g idx p) (a : idOf f₀ ∈ g.domain)
    (b : idOf f₁ ∈ g.domain) : same cfg₀.tall (publish cfg₀.tall idx f₀ f₁) f₀ f₁ :=
  (e.ok.identify (g.bound _ a) (g.bound _ b) (g.bound _ a) (g.bound _ b)).mpr
    (.inr ⟨.inl rfl,.inr rfl⟩)

end Back
end NR15.WP
