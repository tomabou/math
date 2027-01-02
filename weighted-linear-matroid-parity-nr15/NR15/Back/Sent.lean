import NR15.Back.Table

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

def serial (cfg : Settings F X) (i : ℕ) := shift cfg.baseId cfg.low i

structure Assigned (cfg : Settings F X) (g : Book R V A sens)
    (idx : Index F) (p : Atlas R V A) : Prop where
  ok : Union.Legal g.count cfg.tall idx.1
  label : ∀ i < g.count, ∀ j < g.count, Heap.label cfg.tall idx.1 i =
    Heap.label cfg.tall idx.1 j → p.key (serial cfg i) = p.key (serial cfg j)

theorem Assigned.later (e : Assigned cfg₀ g idx p) (w : p.Next q) :
    Assigned cfg₀ g idx q :=
  ⟨e.ok,fun _ a _ b z => w.link (e.label _ a _ b z)⟩

theorem Assigned.put (e : Assigned cfg₀ g idx p) (i : ℕ) (d : Film F) :
    Assigned cfg₀ g (record idx i d) p := ⟨e.ok,e.label⟩

theorem Assigned.equate (e : Assigned cfg₀ g idx p) (a : idOf f₀ ∈ g.domain)
    (b : idOf f₁ ∈ g.domain) (y : same cfg₀.tall idx f₀ f₁) :
    p.key (serial cfg₀ (idOf f₀)) = p.key (serial cfg₀ (idOf f₁)) :=
  e.label _ (g.bound _ a) _ (g.bound _ b) y

theorem Assigned.merge (e : Assigned cfg₀ g idx p) (a : idOf f₀ ∈ g.domain)
    (b : idOf f₁ ∈ g.domain) (y : p.key (serial cfg₀ (idOf f₀)) =
      p.key (serial cfg₀ (idOf f₁))) :
    Assigned cfg₀ g (publish cfg₀.tall idx f₀ f₁) p := by
  have l := g.bound _ a
  have w := g.bound _ b
  refine ⟨e.ok.join l w,?_⟩
  intro i hi j hj h
  rcases (e.ok.identify l w hi hj).mp h with v|⟨u,v⟩
  · exact e.label _ hi _ hj v
  have z (k) (t : k < g.count)
      (r : Union.near (Heap.label cfg₀.tall idx.1) (idOf f₀) (idOf f₁) k) :
      p.key (serial cfg₀ k) = p.key (serial cfg₀ (idOf f₁)) := by
    rcases r with r|r
    · exact (e.label _ t _ l r).trans y
    exact e.label _ t _ w r
  exact (z i hi u).trans (z j hj v).symm

def quota (cfg : Settings F X) (g : Book R V A sens) (idx : Index F) :=
  ((range g.count).image (Heap.label cfg.tall idx.1)).card

theorem quota_max (cfg : Settings F X) (g : Book R V A sens) (idx : Index F) :
    quota cfg g idx ≤ g.count := card_image_le.trans (card_range _).le

theorem same_iff : (decide (Heap.label h idx.1 (idOf f₀) =
    Heap.label h idx.1 (idOf f₁))) = true ↔ same h idx f₀ f₁ :=
  by simp only [same,decide_eq_true_eq]

end Back
end NR15.WP
