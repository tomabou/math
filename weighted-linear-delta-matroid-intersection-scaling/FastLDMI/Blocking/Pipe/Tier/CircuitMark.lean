import FastLDMI.Blocking.Pipe.Tier.CircuitPanel

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire
open Finset LDMI Micro Arms.Dag Spool
open MM (Result)
open Control
noncomputable section
set_option synthInstance.maxSize 1800

variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {T S L H U V W : Finset I} {F Z : Finset X} {A B : I → I → K}
    {i j k : I} {a b e : X} {x y : I → K} {φ ψ χ : I → I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X} {c : Machine I X}
    {m n t u v l r : ℕ}

variable {p p' p'' : Pad I} {R R' R'' : Frame I}

variable {q : Room d} {s : Table q I K} {b₀ b₁ : Memo X I K}
    {Y G : Type} {P : Pad I → Y → Prop} {Q : Pad I → G → Prop}
    {z : Result (Table q I K × Y)}

variable [Fintype X]

variable {xx yy : List (Ack I K)} {rs rt : List (Reply I K)}
    {ord : I → X} {rx : Ack I K} {ry : Reply I K}
    {π : Option (Plan I K)} {τ : Option (LayoutPlan I K)}
    {f : ForkData I X K} {w : Option (X × (I → K))}

variable {ij : ℕ × ℕ} {uv : Sides I}

variable {α β γ : Panel I}


namespace Panel

def mark (a : Panel I) (n : ℕ) : Panel I := ⟨a.pad,n::a.refs⟩

theorem mark_size (α : Panel I) (n : ℕ) : (α.mark n).size = α.size + 1 := by
  simp [mark,size,Nat.add_assoc]

theorem mark_iff (α : Panel I) (n : ℕ) (χ : I → I) :
    Circuit.grouped (α.mark n).pad.board (α.mark n).refs χ ↔
      SameClass χ (α.pad.image n) ∧ Circuit.grouped α.pad.board α.refs χ := by
  simp only [mark,Circuit.grouped,List.forall_mem_cons,Pad.image]

theorem move_mark (α : Panel I) (n : ℕ) : α.Moves (α.mark n) :=
  ⟨.refl _,fun χ h => ((α.mark_iff _ χ).mp h).2⟩

theorem marked (h : Mask (α.frame S L φ T) α.pad n U)
    (g : ((α.mark n).frame S L φ T).allow χ) : SameClass χ U := by
  obtain ⟨x,y⟩ := (α.mark_iff _ _).mp g.2
  exact (h.expand ⟨g.1,y⟩).mp x

theorem Ok.mark (h : α.Ok A S L φ) (u : Mask (α.frame S L φ T) α.pad n U)
    (v : Dye A S L U x) : (α.mark n).Ok A S L φ := by
  obtain ⟨us,d,k⟩ := h.groups
  refine ⟨List.forall_mem_cons.mpr ⟨⟨u.valid,u.part.trans v.sub⟩,h.live⟩,
    U::us,List.forall_mem_cons.mpr ⟨⟨x,v⟩,d⟩,?_⟩
  intro χ a
  rw [mark_iff,List.forall_mem_cons,← k χ a]
  constructor
  · intro g
    exact ⟨(u.expand ⟨a,g.2⟩).mp g.1,g.2⟩
  intro g
  exact ⟨(u.expand ⟨a,g.2⟩).mpr g.1,g.2⟩

theorem Echo.move (e₀ : Echo (α.frame S L φ T) α.pad rx ry)
    (g : α.Moves β) (t : T ⊆ U) :
    Echo (β.frame S L φ U) β.pad rx ry :=
  (e₀.grow g.ext).later (g.frame t)

end Panel


end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire
