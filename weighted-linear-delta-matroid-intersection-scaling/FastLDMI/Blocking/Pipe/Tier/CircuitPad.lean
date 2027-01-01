import FastLDMI.Blocking.Pipe.Tier.CircuitCoarse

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

/-- The newest gate is first. The empty mask is shared as gate number zero.
Only the list and its cached length are run-time data. -/
structure Pad (I : Type) [LinearOrder I] where
  board : Circuit I
  next : ℕ
  counted : board.length = next
  sound : Circuit.sound board
  pos : 0 < next
  zero : Circuit.eval board 0 = ∅

namespace Pad
variable {p p' p'' : Pad I}

def beginPad (I : Type) [LinearOrder I] : Pad I :=
  ⟨[.empty],1,rfl,⟨trivial,trivial⟩,by decide,rfl⟩

def image (p : Pad I) := Circuit.eval p.board

structure Ext (p q : Pad I) : Prop where
  len : p.next ≤ q.next
  keeps : ∀ {n}, n < p.next → q.image n = p.image n

theorem Ext.refl (p : Pad I) : p.Ext p := ⟨le_rfl,fun _ => rfl⟩

theorem Ext.trans (a : p.Ext p') (b : p'.Ext p'') : p.Ext p'' :=
  ⟨a.len.trans b.len,fun h => (b.keeps (h.trans_le a.len)).trans (a.keeps h)⟩

def append (p : Pad I) (g : Gate I) (v : g.legal p.next) : Pad I :=
  ⟨g::p.board,p.next+1,by rw [List.length_cons,p.counted],
    ⟨p.counted.symm ▸ v,p.sound⟩,Nat.succ_pos _,by
      rw [Circuit.eval,p.counted,if_neg p.pos.ne,p.zero]⟩

theorem append_ext (p : Pad I) (g : Gate I) (v : g.legal p.next) : p.Ext (p.append g v) := by
  refine ⟨Nat.le_succ _,?_⟩
  intro n h
  simp only [image,append,Circuit.eval,p.counted,if_neg h.ne]

theorem newest (p : Pad I) (g : Gate I) (v : g.legal p.next) :
    (p.append g v).image p.next = g.run p.image := by
  rw [image,append];simp only [Circuit.eval,p.counted,if_true,image]

def singleton (p : Pad I) (i : I) := p.append (.atom i) trivial

def unite (p : Pad I) (a b : ℕ) :=
  if h : a < p.next ∧ b < p.next then p.append (.join a b) h else p

end Pad

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire
