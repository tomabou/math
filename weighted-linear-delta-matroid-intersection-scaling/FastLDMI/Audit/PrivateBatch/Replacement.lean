import FastLDMI.Audit.PrivateBatch.Layout
import FastLDMI.Audit.PrivateBatch.Session
import FastLDMI.Execution.Subcall.Realize

/-! # Replacing one table entry

The entry is selected at the calling site. The correspondence below has
one clause for each of the eleven entries, not a test of task equality.
-/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Audit.PrivateBatch
open Global Numeric Numeric.Dynamic Subcalls
noncomputable section

set_option maxHeartbeats 400000
set_option maxRecDepth 3700
set_option synthInstance.maxSize 2500

variable {A B C O K : Type} [Field K] [DecidableEq K] {m i : ℕ}
    {p : Bank m i K} {op : Scaling.Task A B}


abbrev Alternate (O : Type) (m i : ℕ) (K : Type) :=
  let S := Packet (Term m i) (Fin i) K
  (Fin i → ℤ) → Program O S S

variable {b : Subcalls.Book p} {alt : Alternate O m i K} {δ : O → ℕ}
    {f : O → CellOrigin.Isolated.Trace C}

structure Upgrades (b : Subcalls.Book p) (alt : Alternate O m i K) (δ : O → ℕ)
    (f : O → CellOrigin.Isolated.Trace C) : Prop where
  aligned : ∀ w, Aligned δ (alt w) (b.upper.batch w).code.run
  layout : ∀ ⦃w x y j k⦄, alt w x y j k → Layout f j k

inductive Unchanged (b : Subcalls.Book p) :
    {A B : Type} → {op : Scaling.Task A B} → Translation op → Prop
  | harvest : Unchanged b (Subcalls.Book.harvest p)
  | rebuild : Unchanged b b.upper.rebuild
  | watch (w : Fin i → ℤ) : Unchanged b (b.upper.watch w)
  | prepare (w : Fin i → ℤ) : Unchanged b (Subcalls.Book.prepare p w)
  | sizes : Unchanged b b.moves.sizes
  | individual : Unchanged b b.moves.individual
  | trial (z : Zone) : Unchanged b (b.moves.trial z)
  | advance : Unchanged b b.moves.advance
  | high : Unchanged b b.moves.high
  | low (z : Zone) : Unchanged b (b.moves.low z)

def keep (s : Translation op) : Program O A B :=
  fun x y j l => j = [] ∧ s.code.run x y l

inductive Replace (b : Subcalls.Book p) (alt : Alternate O m i K) :
    {A B : Type} → {op : Scaling.Task A B} → Translation op → Program O A B → Prop
  | keep {A B : Type} {op : Scaling.Task A B} {s : Translation op}
      (h : Unchanged b s) : Replace b alt s (PrivateBatch.keep s)
  | batch (w : Fin i → ℤ) : Replace b alt (b.upper.batch w) (alt w)

variable {s : Translation op} {u : Program O A B}

theorem replaceable (alt : Alternate O m i K) (g : b.Listed s) :
    ∃ u, Replace b alt s u := by
  cases g with
  | harvest => exact ⟨_,.keep .harvest⟩
  | rebuild => exact ⟨_,.keep .rebuild⟩
  | watch w => exact ⟨_,.keep (.watch w)⟩
  | batch w => exact ⟨_,.batch w⟩
  | prepare w => exact ⟨_,.keep (.prepare w)⟩
  | sizes => exact ⟨_,.keep .sizes⟩
  | individual => exact ⟨_,.keep .individual⟩
  | trial z => exact ⟨_,.keep (.trial z)⟩
  | advance => exact ⟨_,.keep .advance⟩
  | high => exact ⟨_,.keep .high⟩
  | low z => exact ⟨_,.keep (.low z)⟩

theorem upholds (a : Upgrades b alt δ f) (h : Replace b alt s u) :
    Aligned δ u s.code.run ∧ ∀ ⦃x y j k⦄, u x y j k → Layout f j k := by
  cases h with
  | keep e =>
    refine ⟨⟨?_,?_,?_⟩,?_⟩
    · exact fun ⦃_ _ _⦄ g => ⟨[],_,⟨rfl,g⟩,Nat.add_zero _⟩
    · rintro x y j k ⟨rfl,g⟩
      exact ⟨_,g,Nat.add_zero _⟩
    · rintro x y z j j' k k' ⟨rfl,g⟩ ⟨rfl,g'⟩
      obtain ⟨rfl,rfl⟩ := s.code.unique g g'
      exact ⟨rfl,rfl,rfl⟩
    · rintro x y j k ⟨rfl,_⟩
      exact .empty _
  | batch w => exact ⟨a.aligned w,a.layout (w:=w)⟩

/-- Same service, same arguments, same result. The two tapes remain separate.
Their lengths need not agree. -/
def Delivery (b : Subcalls.Book p) (alt : Alternate O m i K)
    (j : CallTree.Job) (l : Tape) (i : List O) (k : Tape) :=
  ∃ (s : Translation j.op) (u : Program O j.source j.target),
    b.Listed s ∧ Replace b alt s u ∧ s.code.run j.arg j.effect.result l ∧
      u j.arg j.effect.result i k

theorem redirect (a : Upgrades b alt δ f) {j : CallTree.Job} {l : Tape} (g : b.Receipt j l) :
    ∃ i k, Delivery b alt j l i k := by
  obtain ⟨s,g,e⟩ := g
  obtain ⟨u,h⟩ := replaceable alt g
  obtain ⟨i,k,t,_⟩ := (upholds a h).1.forward e
  exact ⟨i,k,s,u,g,h,e,t⟩

theorem delivered (a : Upgrades b alt δ f) {j : CallTree.Job} {l k : Tape} {v : List O}
    (g : Delivery b alt j l v k) :
    b.Receipt j l ∧ Layout f v k ∧ elapsed k + saved δ v = elapsed l := by
  obtain ⟨s,u,e,h,z,t⟩ := g
  obtain ⟨sync,lay⟩ := upholds a h
  obtain ⟨r,q,l'⟩ := sync.backward t
  rw [(s.code.unique q z).2] at l'
  exact ⟨⟨s,e,z⟩,lay t,l'⟩


end
end FastLDMI.Audit.PrivateBatch
