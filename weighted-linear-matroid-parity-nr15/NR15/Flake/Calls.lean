import NR15.Flake.Pair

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


structure Related (c c' : Handoff.Call F) : Prop where
  data : c.1 = c'.1
  axes : count c = count c'
  low : Snapshot c.2.1.2 c'.2.1.2
  high : Snapshot c.2.2.1 c'.2.2.1
  depth : c.2.2.2 = c'.2.2.2

theorem Related.pair (e : Related c c') (u b) (G) :
    Similar (Journal.task (ask c u b G)) (Journal.task (ask c' u b G)) := by
  have h : c.2.1.1 = c'.2.1.1 := e.axes
  constructor
  · simp only [Journal.task,ask,Rim.task,e.data]
  · simp only [Journal.task,ask,Rim.task,e.data]
  · simp only [Journal.task,ask,Rim.task,e.depth,h]
    exact mirror _ e.low _
  · simp only [Journal.task,ask,Rim.task,e.depth,h]
    exact mirror _ e.high _
  · simp only [Journal.task,ask,Rim.task,h,leaves e.high]

theorem Related.paid (e : Related c c') (p : Journal.PaidAt δ (ask c u b A) T) :
    Journal.PaidAt δ (ask c' u b A) T := by
  obtain ⟨k,N,D,v⟩ := p
  refine ⟨?_,N,D,(e.pair _ _ _).ready v⟩
  change (count c':ℝ) ≤ T
  rw [← e.axes]; exact k

theorem Related.use (e : Related c c') (u b A) :
    Handoff.use c u b A = Handoff.use c' u b A := (e.pair u b A).send

theorem Related.use' (e : Related c c') (u b A) :
    Journal.applyTo (ask c u b A) = Journal.applyTo (ask c' u b A) := (e.pair u b A).send

structure Pairs (x₀ x₁ : Handoff.Batch F) : Prop where
  call : Related x₀.1.1 x₁.1.1
  dims : x₀.1.2 = x₁.1.2
  mats : x₀.2 = x₁.2

theorem Pairs.frame (h : Pairs x₀ x₁) (r) : Handoff.frame r x₀ = Handoff.frame r x₁ := by
  simp only [Handoff.frame,h.call.axes,h.dims]

theorem Pairs.cross (h : Pairs x₀ x₁) : Handoff.cross x₀ = Handoff.cross x₁ := by
  simp only [Handoff.cross,Handoff.query,h.frame,h.call.axes,h.dims,h.mats,h.call.use']

theorem Pairs.ready (h : Pairs x₀ x₁) (v : Handoff.Ready δ x₀ T) :
    Handoff.Ready δ x₁ T := by
  refine ⟨v.pos,?_,?_,?_,?_⟩
  · rw [← h.call.axes];exact v.wide
  · rw [← h.dims];exact v.rows
  · intro r;rw [← h.frame];exact v.area r
  · intro r
    have q := v.pass r
    unfold Handoff.query at q ⊢
    rw [h.frame,h.mats] at q
    exact h.call.paid q


end NR15.Flake
