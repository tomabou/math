import FastLDMI.Audit.ScalarMachine.Syntax

/-!
# The finite text of an arithmetic controller

The text retains every instruction tag, literal, sequencing edge and loop
extent. Only type annotations are omitted. Extent substitution acts on the
four loop instructions alone.
-/

namespace FastLDMI.Audit.ScalarMachine

open Numeric Numeric.Machine Steps Steps.Evaluation

inductive Op where
  | copy | left | right | read | test | eqIndex | eqNat | eqBool | eqRule
  | low (n : Fin 257) | flag (b : Bool) | tag (r : Rule)
  | plus | minus | times | le | lt | integer | and | or | xor | not | none | some
  | verts | edges | src | dst | shade | side | pos | len

def opcode {A B : Type} (a : Primitive A B) : Op :=
  match a with
  | .low n => .low n
  | .flag b => .flag b
  | .tag r => .tag r
  | .copy => .copy
  | .left => .left
  | .right => .right
  | .read => .read
  | .test => .test
  | .eqIndex => .eqIndex
  | .eqNat => .eqNat
  | .eqBool => .eqBool
  | .eqRule => .eqRule
  | .plus => .plus
  | .minus => .minus
  | .times => .times
  | .le => .le
  | .lt => .lt
  | .integer => .integer
  | .and => .and
  | .or => .or
  | .xor => .xor
  | .not => .not
  | .none => .none
  | .some => .some
  | .verts => .verts
  | .edges => .edges
  | .src => .src
  | .dst => .dst
  | .shade => .shade
  | .side => .side
  | .pos => .pos
  | .len => .len

inductive Layout where
  | atom (op : Op)
  | pair (p q : Layout)
  | seq (p q : Layout)
  | bind (p q : Layout)
  | branch (b p q : Layout)
  | option (b p q : Layout)
  | table (m : ℕ) (p : Layout)
  | mask (m : ℕ) (p : Layout)
  | forward (m : ℕ) (p q : Layout)
  | backward (m : ℕ) (p q : Layout)
  | tree (a b c d e f g h : Layout)

def layout (σ : ℕ → ℕ) {A B : Type} (p : Instruction A B) : Layout :=
  match p with
  | .atom op => .atom (opcode op)
  | .pair p q => .pair (layout σ p) (layout σ q)
  | .seq p q => .seq (layout σ p) (layout σ q)
  | .bind p q => .bind (layout σ p) (layout σ q)
  | .branch b p q => .branch (layout σ b) (layout σ p) (layout σ q)
  | .option b p q => .option (layout σ b) (layout σ p) (layout σ q)
  | .table m p => .table (σ m) (layout σ p)
  | .mask m p => .mask (σ m) (layout σ p)
  | .forward m p q => .forward (σ m) (layout σ p) (layout σ q)
  | .backward m p q => .backward (σ m) (layout σ p) (layout σ q)
  | .tree a b c d e f g h => .tree (layout σ a) (layout σ b) (layout σ c)
      (layout σ d) (layout σ e) (layout σ f) (layout σ g) (layout σ h)

def Layout.plug (τ : ℕ → ℕ) : Layout → Layout
  | .atom op => .atom op
  | .pair p q => .pair (p.plug τ) (q.plug τ)
  | .seq p q => .seq (p.plug τ) (q.plug τ)
  | .bind p q => .bind (p.plug τ) (q.plug τ)
  | .branch b p q => .branch (b.plug τ) (p.plug τ) (q.plug τ)
  | .option b p q => .option (b.plug τ) (p.plug τ) (q.plug τ)
  | .table m p => .table (τ m) (p.plug τ)
  | .mask m p => .mask (τ m) (p.plug τ)
  | .forward m p q => .forward (τ m) (p.plug τ) (q.plug τ)
  | .backward m p q => .backward (τ m) (p.plug τ) (q.plug τ)
  | .tree a b c d e f g h => .tree (a.plug τ) (b.plug τ) (c.plug τ)
      (d.plug τ) (e.plug τ) (f.plug τ) (g.plug τ) (h.plug τ)

def program (σ : ℕ → ℕ) {A B : Type} {f : A → B} (p : Prog f) : Layout :=
  layout σ (compile p)

variable {A B : Type} {f : A → B}

theorem layout_plug (τ : ℕ → ℕ) (p : Instruction A B) :
    (layout id p).plug τ = layout τ p := by
  induction p <;> simp_all only [layout, Layout.plug, id_eq]

theorem program_plug (τ : ℕ → ℕ) (p : Prog f) :
    (program id p).plug τ = program τ p :=
  layout_plug τ (compile p)

theorem program_cast (σ : ℕ → ℕ) (p : Prog f) {g : A → B} (e : ∀ x, f x = g x) :
    program σ (p.cast e) = program σ p := by rw [program,compile_cast,program]

end FastLDMI.Audit.ScalarMachine
