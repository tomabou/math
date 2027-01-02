import NR15.Flake.Calls

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flake


open NR53 NR53.Front NR15.Frost NR15.Ridge NR15.Mouth
variable {F : Type} [Field F] [DecidableEq F] {n u b t k l m d i j H N D : ℕ}
  {z z' w w' : Cabinet F} {v v' : Glass F} {s s' : Guide F} {p : Scale}
  {h h' : Pile F} {f : Mem Bool} {r : Bool} {α : Mem ℕ} {π : Mem ℤ} {A B : Grid F}
  {δ T : ℝ}
variable {Y Y' : Rim.Job F}

open NR15.Handoff
variable {c c' : Handoff.Call F} {x₀ x₁ : Handoff.Batch F} {d₀ d₁ : Handoff.Step F}


structure Kept (d₀ d₁ : Handoff.Step F) : Prop where
  call : Related d₀.1.1.1 d₁.1.1.1
  dims : d₀.1.1.2 = d₁.1.1.2
  bits : d₀.1.2 = d₁.1.2
  mats : d₀.2 = d₁.2

theorem Kept.turn (h : Kept d₀ d₁) : Handoff.turn d₀ = Handoff.turn d₁ := by
  simp only [Handoff.turn,Handoff.piece,h.dims,h.bits,h.mats,h.call.use']

theorem Kept.good (h : Kept d₀ d₁) (v : Handoff.Good δ d₀ T) :
    Handoff.Good δ d₁ T := by
  refine ⟨v.pos,?_,?_,?_⟩
  · rw [← h.dims];exact v.size
  · rw [← h.bits,← h.dims];exact v.amount
  · unfold Handoff.piece;rw [← h.mats,← h.dims]
    exact h.call.paid v.fee

variable {j₀ j₁ : Both F}

theorem Pairs.first (h : Pairs j₀ j₁) : Kept (first j₀) (first j₁) := by
  refine ⟨h.call,?_,?_,h.mats⟩
  · exact congrArg₂ Prod.mk (congrArg Prod.fst h.dims) h.call.axes
  · exact (show j₀.1.2.2 = j₁.1.2.2 from congrArg Prod.snd h.dims)

theorem Pairs.second (h : Pairs j₀ j₁) : Kept (second j₀) (second j₁) := by
  refine ⟨h.call,?_,?_,h.first.turn⟩
  · exact congrArg₂ Prod.mk h.call.axes (congrArg Prod.fst h.dims)
  · exact (show j₀.1.2.2 = j₁.1.2.2 from congrArg Prod.snd h.dims)

theorem Pairs.done (h : Pairs j₀ j₁) (v : Handoff.Done δ j₀ T) : Handoff.Done δ j₁ T :=
  ⟨h.first.good v.1,h.second.good v.2⟩


end NR15.Flake
