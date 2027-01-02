import NR15.Flag.ScriptPaid

/-! The observations needed for the replay analysis are local.
The mark order determines the stable ranks of retained targets. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Script
open NR53 NR15.Run NR15.Root.Flag Numerical Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {m n i j k l t L c p a b o w r : ℕ}
    {δ : ℝ} {ι : Type*} {T : ι → ℝ}
    {G H : Mem F}
variable {X : Trial F} {A : Track F} {v : Static.Answers F}

variable {x : Act F}
def alone (x : Act F) : Static.Book F :=
  (((1,fun _ => x.1.2),fun _ => list x),(0,fun _ => 0),fun _ => (x.2.1,fun _ _ => 0))
def switches (x : Act F) := Static.mass (alone x) 0

def pinned (x : Act F) (i k : ℕ) := k < (list x).1 ∧ (list x).2 k = i
def ahead (x : Act F) (i j : ℕ) := ∃ k l, pinned x i k ∧ pinned x j l ∧ k < l

structure Listed (x : Act F) : Prop where
  unique : Set.InjOn (list x).2 (range (list x).1)
  shown : ∀ i, marked x i ↔ ∃ k, pinned x i k

def Fresh (A : Track F) (t i : ℕ) :=
  marked (A.2 t) i ∧ (0 < t → ¬marked (A.2 (t-1)) i)

structure Preserves (A : Track F) : Prop where
  marked : ∀ t < A.1, Listed (A.2 t)
  rank : ∀ t, t+1 < A.1 → ∀ i j,
    Script.marked (A.2 (t+1)) i → Script.marked (A.2 (t+1)) j →
    ahead (A.2 t) i j → ahead (A.2 (t+1)) i j
  fresh : ∀ t < A.1, ∀ i, Fresh A t i → ∀ k < t, ¬Script.marked (A.2 k) i

namespace Listed
variable (h : Listed x)
include h

theorem one (p : pinned x i k) (q : pinned x i l) : k = l :=
  h.unique (mem_range.mpr p.1) (mem_range.mpr q.1) (p.2.trans q.2.symm)

theorem follows (p : pinned x i k) (q : pinned x j l) (a : ahead x i j) : k < l := by
  obtain ⟨b,c,m,n,t⟩ := a
  rw [h.one p m,h.one q n]; exact t

theorem active (p : pinned x i k) : marked x i := (h.shown i).mpr ⟨_,p⟩

end Listed
end NR15.Flag.Script
