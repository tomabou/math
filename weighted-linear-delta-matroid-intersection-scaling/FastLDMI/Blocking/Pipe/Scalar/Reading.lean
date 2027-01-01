import FastLDMI.Blocking.Pipe.Scalar.PacketLog

/-! Reading a whole packet queue. No vector equality test is performed. The shape is fixed by scalar tags and by the lower success bit. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
noncomputable section
variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {T S L H U V : Finset I} {F Z : Finset X} {A B : I → I → K}
    {i k : I} {a b e : X} {x y : I → K} {φ ψ : I → I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X}
    {c : Machine I X}

variable [Fintype I] [Fintype X] {w : Zone I X K}
    {P Q R J B₁ B₂ : Type} {m n t u : ℕ}
    {f : P → Q} {g : P → R} {h : P → J}

variable {st st₀ st₁ st₂ : List (Stroke I X K)} {out₀ out₁ out₂ : List (Reply I K)}
    {p q : PathLog I X K} {mem : Memo X I K}
    {ord : I → X} {r r' : Reply I K} {π : Plan I K}
variable {d₁ d₂ d₃ : DuelLog I X K} {u v : Sides I} {z : FlatLog I X K}
    {loan : Option (X × X)} {split : ForkData I X K}
structure Reading (st : List (Stroke I X K)) (out : List (Reply I K))
    (ps : List (PacketLog I X K)) : Prop where
  valid : ∀ p ∈ ps, PacketLog.valid p
  strokes : ps.flatMap PacketLog.strokes = st
  answers : ps.flatMap PacketLog.answers = out

namespace Reading
variable {ps qs : List (PacketLog I X K)} {p' : PacketLog I X K}

theorem nil : Reading (I:=I) (X:=X) (K:=K) [] [] [] :=
  ⟨by simp,rfl,rfl⟩

theorem cons (h : Reading st out₀ ps) (v : p'.valid) :
    Reading (p'.strokes ++ st) (p'.answers ++ out₀) (p'::ps) := by
  exact ⟨List.forall_mem_cons.mpr ⟨v,h.valid⟩,by rw [List.flatMap_cons,h.strokes],
    by rw [List.flatMap_cons,h.answers]⟩

theorem unique (h : Reading st out₀ ps) (g : Reading st out₀ qs) : ps = qs := by
  induction ps generalizing st out₀ qs with
  | nil =>
    cases qs with
    | nil => rfl
    | cons p t =>
      have e := g.strokes.trans h.strokes.symm
      cases p <;> simp [PacketLog.strokes] at e
  | cons p u ih =>
    cases qs with
    | nil =>
      have e := h.strokes.trans g.strokes.symm
      cases p <;> simp [PacketLog.strokes] at e
    | cons q v =>
      obtain ⟨x,y⟩ := List.forall_mem_cons.mp h.valid
      obtain ⟨z,w⟩ := List.forall_mem_cons.mp g.valid
      have e := h.strokes.trans g.strokes.symm
      have f := h.answers.trans g.answers.symm
      rw [List.flatMap_cons,List.flatMap_cons] at e f
      obtain ⟨rfl,e',f'⟩ := PacketLog.parse x z e f
      rw [ih (qs:=v) ⟨y,e',f'⟩ ⟨w,rfl,rfl⟩]

end Reading

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
