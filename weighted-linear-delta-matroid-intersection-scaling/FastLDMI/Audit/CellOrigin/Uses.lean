import FastLDMI.Audit.CellOrigin.Copies
import FastLDMI.Audit.CellOrigin.Trace
import FastLDMI.Global.Seek.Fields

/-!
# Stored handles in the actual search

Successive nodes may come from unrelated histories. The search compares
two scalar leading entries at a time. The reader uses the price and label
vectors and an ordinary row lookup, with no call to a function that
constructs a matrix entry.
-/

open LDMI Matrix
namespace FastLDMI.Audit.CellOrigin
open Arbor Unroll Tier Tier.Install Pulse

noncomputable section
variable {V K A : Type} [DecidableEq V] [Field K] {k m : ℕ}

open Global Isolated

theorem History.publish {d : Axis V} {X : Matrix V V K} {initial x : Stripe V K}
    {n t : ℕ} (h : History d X initial n x t) (i : V)
    (fresh : x.nodes i ≠ initial.nodes i) {l : ℤ} {f : V → K}
    {b : Bed V K} {a : V → Twig V K} (e : x.nodes i = Twig.fork l f b a) :
    ∃ j s y, j < n ∧ s ≤ t ∧ History d X initial j y s ∧ b = held X y := by
  obtain ⟨j,s,y,p,l',g,_,r,u⟩ := (h.origin i).resolve_left fresh
  rw [Instruction.parent,e] at r
  exact ⟨j,s,y,l',by omega,g,(Twig.fork.inj r).2.2.1⟩

namespace Uses

/-- The current descriptor contains the two handles used by entry.
The price test can finish before either handle is needed. -/
def leading (X : Matrix V V K) (y : Stripe V K) (i j : V) : Steps.Evaluation K :=
  let c := y.q i
  let b := y.q j
  let z : List Steps.Event :=
    [.load,.fetch,.fetch,.arithmetic,.literal,.compare,.branch]
  if c+b = 0 then
    let e := entry X y.m i j
    ⟨e.value,z ++ [.load,.load] ++ e.events⟩
  else ⟨0,z ++ [.literal]⟩

theorem leading_fits (X : Matrix V V K) (y : Stripe V K) (i j : V) :
    Fits (scalar (leading X y i j)) (Seek.leading (held X y) i j) := by
  obtain ⟨e,b⟩ := entry_exact X y.m i j
  have f : (held X y).B i j = Replay.marked y.m X i j := by rw [held_eq];rfl
  have g : (held X y).q = y.q := rfl
  simp only [Fits,scalar_val,scalar_time,leading,Seek.leading,bind_val,bind_time,ref_val,
    ref_time,Pulse.read,intAdd,intEq,test_time,test_val,cell_val,cell_time,decide_eq_true_eq,g,f]
  split
  · simp only [e,List.length_append,List.length_cons,List.length_nil]
    exact ⟨trivial,by omega⟩
  · exact ⟨rfl,show 8 ≤ 21 by decide⟩

variable [DecidableEq K]

def compare (X Y : Matrix V V K) (u v : Stripe V K) (i j : V) : Trace Bool := do
  let a ← scalar (leading Y v i j)
  let b ← scalar (leading X u i j)
  paid (Seek.same a b)

theorem compare_fits (X Y : Matrix V V K) (u v : Stripe V K) (i j : V) :
    Fits (compare X Y u v i j) (Seek.compare (held X u) (held Y v) i j) := by
  unfold compare Seek.compare
  apply Fits.seq (leading_fits _ _ _ _); intro a
  apply Fits.seq (leading_fits _ _ _ _); intro b
  exact lifted _

def corner {U : Type} (e : U → V) (X Y : Matrix V V K) (u v : Stripe V K)
    (i j : U) : Trace Bool := do
  let r ← paid (Pulse.read e i)
  let s ← paid (Pulse.read e j)
  let b ← compare X Y u v r s
  let c ← compare X Y u v s r
  paid (Pulse.both b c)

theorem corner_fits {U : Type} (e : U → V) (X Y : Matrix V V K)
    (u v : Stripe V K) (i j : U) :
    Fits (corner e X Y u v i j) (Seek.corner e (held X u) (held Y v) i j) := by
  unfold corner Seek.corner
  apply Fits.seq (lifted _); intro r
  apply Fits.seq (lifted _); intro s
  apply Fits.seq (compare_fits _ _ _ _ _ _); intro a
  apply Fits.seq (compare_fits _ _ _ _ _ _); intro b
  exact lifted _

theorem actual {d : Axis V} {X Y : Matrix V V K} {x y x' y' : Stripe V K}
    {n t a b : ℕ} (hx : History d X x n x' t) (hy : History d Y y a y' b)
    (i j : V) (fx : x'.nodes i ≠ x.nodes i) (fy : y'.nodes j ≠ y.nodes j)
    {l m : ℤ} {f g : V → K} {J R : Bed V K} {p q : V → Twig V K}
    (e : x'.nodes i = Twig.fork l f J p) (s : y'.nodes j = Twig.fork m g R q) :
    ∃ u v, ∀ {U : Type} (axis : U → V) (r z : U),
      Fits (corner axis X Y u v r z) (Seek.corner axis J R r z) := by
  obtain ⟨_,_,u,_,_,_,rfl⟩ := hx.publish i fx e
  obtain ⟨_,_,v,_,_,_,rfl⟩ := hy.publish j fy s
  exact ⟨u,v,fun axis r z => corner_fits axis X Y u v r z⟩

end Uses

end
end FastLDMI.Audit.CellOrigin
