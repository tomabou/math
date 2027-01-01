import FastLDMI.Blocking.Pipe.Tier.CircuitState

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


/-- Read the preceding pair and pass its fields and the continuation
environment. Include the call and return of the enclosing procedure. -/
def chain (z : Result (Table q I K × Y)) (f : Y → Op q I K G) :
    Result (Table q I K × G) :=
  let t := f z.value.2 z.value.1
  ⟨t.value, z.cost + fields 2 + callWith 4 + t.cost + produce 2⟩

namespace Run

theorem weaken (h : Run R s b₀ P z n) (v : n ≤ m) : Run R s b₀ P z m :=
  ⟨h.ext,h.store,h.post,h.growth.trans (Nat.add_le_add_left v _),
    h.time.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ v) _)⟩

theorem changePost {P' : Pad I → Y → Prop} (h : Run R s b₀ P z n)
    (g : ∀ {p' y}, s.pad.Ext p' → P p' y → P' p' y) : Run R s b₀ P' z n :=
  ⟨h.ext,h.store,g h.ext h.post,h.growth,h.time⟩

theorem chain {f : Y → Op q I K G} (h : Run R s b₀ P z n)
    (g : ∀ s' y, s.pad.Ext s'.pad → Stores R s' b₀ → P s'.pad y →
        Run R s' b₁ Q (f y s') m) :
    Run R s b₁ Q (Wire.chain z f) (n + 1 + m) := by
  have y := g _ _ h.ext h.store h.post
  refine ⟨h.ext.trans y.ext,y.store,y.post,?_,?_⟩
  · have t := h.growth
    have u := y.growth
    simp only [Wire.chain]
    omega
  have t := h.time
  have u := y.time
  have e : fields 2 + callWith 4 + produce 2 ≤ rate q := by unfold rate;scalar_charges
  simp only [Wire.chain,add_mul,one_mul]
  omega

end Run

/-- Copy a returned value or one newly formed record of at most
four fields, together with an optional tag and the table. -/
def done (y : Y) (s : Table q I K) : Result (Table q I K × Y) :=
  ⟨(s,y),fields 4 + formNode 4 + formNode 1 + produce 2⟩

theorem Stores.done {y : Y} (h : Stores R s b₀) (a : P s.pad y) :
    Run R s b₀ P (Wire.done y s) 1 := by
  exact ⟨.refl _,h,a,Nat.le_succ _,by simp only [Wire.done,rate];scalar_charges⟩


end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire
