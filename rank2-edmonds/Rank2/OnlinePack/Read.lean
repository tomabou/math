import Rank2.OnlinePack.Tape

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlinePack
open Online Online.Ordinal
open Forest Forest.Circuit Code
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}

variable {α : Type} {u s v t p : ℕ} {l : List (Test α)}

def polarity (b : Bool) : Atom α := if b then .minus else .one

def decode : Step α → Matrix (Fin 4) (Fin 4) (Atom α)
  | .duplicate => !![.one,.one,.zero,.zero;
                     .zero,.zero,.zero,.zero;
                     .zero,.zero,.zero,.zero;
                     .zero,.zero,.zero,.zero]
  | .start => !![.one,.zero,.zero,.one;
                 .zero,.one,.zero,.zero;
                 .zero,.zero,.one,.zero;
                 .zero,.zero,.zero,.zero]
  | .times p => !![.one,.zero,.zero,.zero;
                   .zero,.one,.zero,.zero;
                   .zero,.zero,.one,.zero;
                   .zero,.zero,.zero,.ref p]
  | .collect b => !![.one,.zero,.zero,.zero;
                     .zero,.one,.zero,.zero;
                     .zero,.zero,.one,.zero;
                     .zero,.zero,polarity b,.zero]
  | .finish => !![.zero,.zero,.zero,.zero;
                  .zero,.one,.zero,.zero;
                  .one,.zero,.zero,.zero;
                  .zero,.zero,.zero,.zero]
  | .exchange => !![.zero,.one,.zero,.zero;
                    .one,.zero,.zero,.zero;
                    .zero,.zero,.zero,.zero;
                    .zero,.zero,.zero,.zero]
  | .result b => !![polarity b,.zero,.zero,.zero;
                    .one,.zero,.zero,.zero;
                    .zero,.zero,.zero,.zero;
                    .zero,.zero,.zero,.zero]
  | .nop => !![.one,.zero,.zero,.zero;
               .zero,.one,.zero,.zero;
               .zero,.zero,.one,.zero;
               .zero,.zero,.zero,.one]


theorem decode_eq (q : Circuit.Step α) : decode q = q.matrix := by
  cases q <;> rfl

structure Schedule (l : List (Test α)) (u : ℕ) where
  raw : Vector (Circuit.Step α) u
  correct : ∀ i, raw.get i = schedule (compile l) u i

@[macro_inline] def Schedule.read (v : Schedule l u) (i : Merge.Slot u 3) : Atom α :=
  decode (v.raw.get i.1) i.2.1 i.2.2

theorem Schedule.slot (v : Schedule l u) (i : Merge.Slot u 3) :
    v.read i = Circuit.slot l u i := by rw [read,decode_eq,v.correct];rfl

theorem create_cost (l : List (Test α)) (u : ℕ) :
    (create l u).work+16 ≤ 16384*(u+1) := by
  have := (instructions_ok l u).2.1
  simp only [create,Run.step]
  omega

end Rank2.OnlinePack

