import FastLDMI.Global.Cpu

/-! # Paid bindings for the physical interface -/

open Matrix Finset LDMI LDMI.Check Sum
open scoped Matrix symmDiff

namespace FastLDMI.Global

open Scaling Numeric Numeric.Dispatch Numeric.Dynamic Polar Arbor Tier Tier.Panel
  Tier.Install Tier.Service Tier.Tail Distance Gliding.Numeral

noncomputable section

variable {T I K W : Type} [Field K] [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
    {A A' : Mat (Axes T I) K} {α : I → ℤ} {B : Numeric.Tree T W}
    {y y' : Face T I K} {f f' : Tier.Install.Snapshot T I K}
    {U U' : Store (Axes T I) K} {x x' : Memory T I K}
    {D D' : MatrixD (Axes T I) W}
    {N M u γ κ R d ρ τ fee : ℕ}

/-- A command after its input parameters have been bound. -/
abbrev Action (C : Type) := C → ℕ → Prop

namespace Action
variable {L J C : Type} {op : Scaling.Task L J} {a : L} {b : J} {c : C}
    {r : Action L} {f : L → Action C} {w : ℕ}

def Unique (r : Action C) : Prop :=
  ∀ {a b t u}, r a t → r b u → a = b ∧ t = u

/-- A scalar or fixed-size record computation. -/
def calcOn (q : Pulse C) : Action C := fun c u => c = q.val ∧ u = q.time

def stop : Action C := fun _ _ => False

/-- Calling a subroutine binds the argument, enters the subroutine and
returns a reference to the caller. The argument and result records are
filled by the surrounding code. -/
def invoke (op : Scaling.Task L J) (q : Pulse L) : Action J :=
  fun j t => ∃ u, op q.val j u ∧ t = q.time+1+u+1

/-- A local reference is installed for the result. -/
def chain (r : Action L) (f : L → Action C) : Action C :=
  fun c t => ∃ l u v, r l u ∧ f l c v ∧ t = u+1+v

/-- A read of a tag followed by a conditional jump. -/
def branch (b : Bool) (l r : Action C) : Action C :=
  fun c t => ∃ u, (if b then l else r) c u ∧ t = 2+u

def decode (o : Option L) (h : L → Action C) : Action C :=
  fun c t => ∃ u, (match o with | none => stop | some x => h x) c u ∧ t = 3+u

theorem unique_calc (p : Pulse C) : Unique (calcOn p) :=
  fun a b => ⟨a.1.trans b.1.symm,a.2.trans b.2.symm⟩

theorem unique_invoke (s : op.Deterministic) (q : Pulse L) : Unique (invoke op q) := by
  rintro c d i j ⟨_,a,rfl⟩ ⟨_,b,rfl⟩
  obtain ⟨rfl,rfl⟩ := s a b
  exact ⟨rfl,rfl⟩

theorem Unique.chain (p : Unique r) (g : ∀ a, Unique (f a)) : Unique (chain r f) := by
  rintro c d i j ⟨l,u,v,a,b,rfl⟩ ⟨l',u',v',a',b',rfl⟩
  obtain ⟨rfl,rfl⟩ := p a a'
  obtain ⟨rfl,rfl⟩ := g _ b b'
  exact ⟨rfl,rfl⟩

theorem unique_branch {l r : Action C} (b : Bool) (p : Unique l) (q : Unique r) :
    Unique (branch b l r) := by
  have s : Unique (if b then l else r) := by split <;> assumption
  rintro c d i j ⟨_,a,rfl⟩ ⟨_,a',rfl⟩
  obtain ⟨rfl,rfl⟩ := s a a'
  exact ⟨rfl,rfl⟩

theorem unique_decode (o : Option L) (g : ∀ a, Unique (f a)) : Unique (decode o f) := by
  have s : Unique (match o with | none => stop | some x => f x) := by
    cases o
    · exact fun e => False.elim e
    · exact g _
  rintro c d i j ⟨_,a,rfl⟩ ⟨_,a',rfl⟩
  obtain ⟨rfl,rfl⟩ := s a a'
  exact ⟨rfl,rfl⟩

theorem branch_true {l r : Action C} {b : Bool} (h : b = true)
    (p : l c w) : branch b l r c (2+w) :=
  ⟨_,by rw [if_pos h]; exact p,rfl⟩

theorem branch_false {l r : Action C} {b : Bool} (h : b = false)
    (p : r c w) : branch b l r c (2+w) :=
  ⟨_,by rw [if_neg (by simp [h])]; exact p,rfl⟩

theorem decode_some {o : Option L} (h : o = some a) (p : f a c w) : decode o f c (3+w) :=
  ⟨_,by rw [h]; exact p,rfl⟩

theorem chain_of {u : ℕ} (p : r a w) (q : f a c u) : chain r f c (w+1+u) :=
  ⟨_,_,_,p,q,rfl⟩

theorem run (q : Pulse L) (p : op q.val b w) :
    invoke op q b (q.time+1+w+1) := ⟨_,p,rfl⟩

theorem eval (q : Pulse C) : calcOn q q.val q.time := ⟨rfl,rfl⟩

end Action

end
end FastLDMI.Global
