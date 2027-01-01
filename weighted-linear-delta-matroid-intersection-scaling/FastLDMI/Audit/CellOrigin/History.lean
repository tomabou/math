import FastLDMI.Audit.CellOrigin.Slots

/-!
# Two instructions for a shared contact table

A fresh fork can record a label vector and its price vector, never a
nested expression for its table. The two constructors describe the two
places that publish these delayed beds. The base table is fixed once for
the entire history, including all of its prefixes.
-/

open LDMI Matrix
namespace FastLDMI.Audit.CellOrigin
open Arbor Unroll Tier Tier.Install Pulse

noncomputable section
variable {V K A : Type} [DecidableEq V] [Field K] {k m : ℕ}

inductive Instruction (V K : Type) where
  | replay (s : Event V K) (a : Replay.Action V K)
  | install {m : ℕ} (e : V ≃ Fin m) (scope : Finset V)
      (len : ℤ) (centre : Fin m) (norm : Fin m → K)

namespace Instruction

def hub : Instruction V K → V
  | .replay _ a => a.hub
  | .install e _ _ j _ => e.symm j

def length : Instruction V K → ℤ
  | .replay s _ => s.len
  | .install _ _ l _ _ => l

def marks (d : Axis V) (x : Stripe V K) : Instruction V K → Pulse (V → V)
  | .replay s a => Replay.Code.retag d s a x
  | .install e D _ j _ => Install.names d x.m D (e.symm j)

def fees (d : Axis V) (x : Stripe V K) : Instruction V K → Pulse (V → ℤ)
  | .replay s a => Replay.Code.prices d s a x
  | .install e D l j _ => Install.prices d x.q D (e.symm j) l

def row (d : Axis V) : Instruction V K → V → K
  | .replay _ a => a.row
  | .install e _ _ _ b => (Install.vector d e b).val

/-- Expansion of the control of the two concrete loops. The equalities
with the actual pulses are proved in Replay and Install. -/
def control (d : Axis V) : Instruction V K → ℕ
  | .replay _ _ =>
    -- steps, two indexed operands, three binds and return, save, five field references
    9 + 2*(3+1) + (3+1) + (16+1) + 5*(1+1)
  | .install e _ _ _ b =>
    -- loop, reads, references, sequence edges, attachment, actual vector
    (3+1+5+1+1) + 3*3 + 15 + 22 + 7 + (Install.vector d e b).time

def parent (d : Axis V) (X : Matrix V V K) (x : Stripe V K) (p : Instruction V K) :=
  Twig.fork p.length (p.row d) (held X x) x.nodes

def children (d : Axis V) (X : Matrix V V K) (x : Stripe V K) (p : Instruction V K) :=
  Install.trees d x.nodes p.hub (p.parent d X x)

def apply (d : Axis V) (X : Matrix V V K) (x : Stripe V K) (p : Instruction V K) :
    Stripe V K :=
  ⟨(p.marks d x).val,(p.fees d x).val,(p.children d X x).val⟩

def ticks (d : Axis V) (X : Matrix V V K) (x : Stripe V K) (p : Instruction V K) : ℕ :=
  p.control d + (p.marks d x).time + (p.fees d x).time + (p.children d X x).time

theorem written (d : Axis V) (X : Matrix V V K) (x : Stripe V K) (p : Instruction V K) :
    Written d (p.marks d x) ∧ Written d (p.fees d x) ∧ Written d (p.children d X x) := by
  refine ⟨?_,?_,?_⟩
  · cases p <;> exact tab_written _ _
  · cases p <;> exact tab_written _ _
  · exact tab_written _ _

theorem next (d : Axis V) (X : Matrix V V K) (x : Stripe V K) (p : Instruction V K)
    (i : V) :
    (p.apply d X x).nodes i = if i = p.hub then p.parent d X x else x.nodes i := by
  simp only [apply, children, trees, tab_val, bind_val, Pulse.equal,
    test_val, ref_val, Pulse.read, decide_eq_true_eq]

end Instruction

inductive History (d : Axis V) (X : Matrix V V K) (initial : Stripe V K) :
    ℕ → Stripe V K → ℕ → Prop where
  | seed : History d X initial 0 initial 0
  | append {n x t} (h : History d X initial n x t) (p : Instruction V K) :
    History d X initial (n+1) (p.apply d X x) (t+p.ticks d X x)

/-- At every key a pointer was either inherited from the initial store
or was made by a specific preceding operation. It costs no extra search
at runtime to determine this provenance. -/
theorem History.origin {d : Axis V} {X : Matrix V V K} {initial x : Stripe V K}
    {n t : ℕ} (h : History d X initial n x t) (i : V) :
    x.nodes i = initial.nodes i ∨
    ∃ j s y, ∃ p : Instruction V K,
      j < n ∧ History d X initial j y s ∧ p.hub = i ∧
      x.nodes i = p.parent d X y ∧ s + p.ticks d X y ≤ t := by
  induction h with
  | seed => exact Or.inl rfl
  | @append n y t h p ih =>
    rw [Instruction.next]
    split
    · exact Or.inr ⟨n,t,y,p,Nat.lt_succ_self _,h,Eq.symm ‹i = _›,rfl,le_rfl⟩
    rcases ih with a|⟨j,s,z,q,b,c,r,e,l⟩
    · exact Or.inl a
    exact Or.inr ⟨j,s,z,q,by omega,c,r,e,by omega⟩

/-- A non-inherited fork reads its payload through one concrete table
regardless of its age, with at most the seven operations of Pulse.cell. -/
theorem History.read {d : Axis V} {M : Pulse (Matrix V V K)} {initial x : Stripe V K}
    {n t : ℕ} (h : History d M.val initial n x t) (b : Dense d M) (i : V)
    (fresh : x.nodes i ≠ initial.nodes i) :
    ∃ j s y, ∃ p : Instruction V K,
      j < n ∧ History d M.val initial j y s ∧
      x.nodes i = Twig.fork p.length (p.row d) (held M.val y) y.nodes ∧
      (∀ a z, ∃ (rows : V → Pulse (V → K)) (line : V → Pulse K),
        M.time = (Cells.table d rows).time + 2 ∧
        (Cells.table d rows).result a = some (rows a).val ∧
        (rows a).time = (Cells.table d line).time ∧
        some (Pulse.cell (held M.val y).B a z).val =
          (if y.m a = y.m z then some 0 else (Cells.table d line).result z) ∧
        ((View.request K a z).run (View.mk y.m M.val)).2 ≤ 7) := by
  obtain ⟨j,s,y,p,l,e,_,r,_⟩ := (h.origin i).resolve_left fresh
  exact ⟨j,s,y,p,l,e,r,concrete_slot d b y⟩

end
end FastLDMI.Audit.CellOrigin
