import FastLDMI.Blocking.Pipe.Tier.CircuitStep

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

variable [Fintype I]

variable {st : Stage q I K} {val : RecordState I X K}
    {ps : List (PacketLog I X K)} {qs : List (Turn I X K)}


theorem length_pos (p : PacketLog I X K) : 1 ≤ p.strokes.length := by
  cases p <;> simp [PacketLog.strokes]

theorem Live.batch (h : Live st A S L H φ val) (a : Guide A S L) (b : Prefix A S L H)
    (t : List.Forall₂ (Turns (α.frame S L φ (H \ S)) α.pad) qs ps)
    (g : α.Moves st.view) (f : Inside (H \ S) (ps.flatMap PacketLog.strokes))
    (m : ∀ U, Reply.loss U ∈ (runPackets A (H \ S) H ord ps val).2 → ∃ v, Dye A S H U v) :
    Issued A S L φ (H \ S) st.view (runPackets A (H \ S) H ord ps val).2
      (Wire.batch A H ord qs st) (130*(ps.flatMap PacketLog.strokes).length)
      ((130*(ps.flatMap PacketLog.strokes).length+1)*rate q + st.table.names.credit) := by
  induction t generalizing st val with
  | nil =>
    refine ⟨h.ok,.refl _,.nil,le_refl _,?_⟩
    simp only [Wire.batch,List.flatMap_nil,List.length_nil,rate]
    scalar_charges
  | @cons x y xs ys t _ ih =>
    rw [List.flatMap_cons] at f
    rw [runPackets] at m ⊢
    have j := h.step (ord:=ord) a b t g f.left
      (fun U e => m U (List.mem_cons.mpr (.inl e.symm)))
    have k := ih j.live (g.trans j.move) f.right
      (fun U e => m U (List.mem_cons.mpr (.inr e)))
    rw [Wire.batch]
    refine ⟨k.ok,j.move.trans k.move,.cons (j.display.move k.move Subset.rfl) k.sent,?_,?_⟩
    · have x₀ := j.growth
      have y₀ := k.growth
      have y₁ := length_pos y
      simp only [List.flatMap_cons,List.length_append]
      omega
    have y₁ := length_pos y
    have time : readNode 2 + callWith 5 + fields 2 + callWith 5 + fields 2 +
        push1 + produce 2 ≤ rate q := by unfold rate;scalar_charges
    have t₁ := j.time
    have t₂ := k.cost
    have y₂ := Nat.mul_le_mul_right (rate q) y₁
    simp only [List.flatMap_cons,List.length_append,Nat.mul_add,Nat.add_mul,
      Nat.mul_assoc,one_mul] at t₁ t₂ y₂ ⊢
    omega


end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire
