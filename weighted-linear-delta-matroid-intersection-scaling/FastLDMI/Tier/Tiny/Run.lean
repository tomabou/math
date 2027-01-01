import FastLDMI.Tier.Tiny.Step

/-! # Conditionally charging a local solve -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Tiny
open Polar Arbor Sectional Trail
noncomputable section
variable {V U W K : Type} [DecidableEq V] [Fintype V] [Field K]
    [DecidableEq W] [Fintype W] [DecidableEq U] [Fintype U]
    {P Q : Book V K} {Y Z : Bin V K} {L M N : Polar.Change V K}
    {X A B : Matrix V V K} {x y : Store V K} {c d : V → Prop} {h i j : V}
    {q p : V → ℤ} {e : U → V} {C D J : Finset V}
    {m n a b : ℕ}

variable {δ : ℤ} {w w' : Work V K} {R : Matrix V V K} {l : List V}
    {E : Matrix (V ⊕ V) V K} {g : V → V} {S : Finset V}

variable {alg : FastLDMI.Small.Patch V (V ⊕ V) K} {t : ℕ}


open Pulse

theorem conditional {U : Type} {P : Prop} {test : Pulse Bool}
    {a b : Unit → Pulse U} {t u : ℕ} {Q : U → Prop}
    (d : test.val ↔ P) (e : test.time ≤ t)
    (y : P → (a ()).Ensures Q u) (n : ¬P → (b ()).Ensures Q u) :
    (do
      let q ← test
      Pulse.test q a b).Ensures Q (t+1+(2+u)) := by
  simp only [Ensures,bind_val,bind_time,test_val,test_time]
  split
  · next p => exact ⟨(y (d.mp p)).1,Nat.add_le_add (Nat.add_le_add_right e 1)
        (Nat.add_le_add_left (y (d.mp p)).2 2)⟩
  next p => exact ⟨(n (mt d.mpr p)).1,Nat.add_le_add (Nat.add_le_add_right e 1)
      (Nat.add_le_add_left (n (mt d.mpr p)).2 2)⟩

theorem Valid.one {r : Axis V} {u : Axis (V ⊕ V)}
    (v : Valid alg t n m r u δ P Q Y x L D J X)
    (p : h ∉ S) (z : Stable m δ Q Y x L J X B S w) :
    (process alg r u x D J P.mate P.pay Q.pay w h).Ensures
      (Stable m δ Q Y x L J X B (insert h S)) (allowance t n m D x.m h) := by
  obtain ⟨M,A,z⟩ := z
  let b := 4+r.len*13+1+(5*t*n*m*(D ∩ area x.m h).card+1+(10+n*27+costWrite n (area x.m h).card))
  have a : 2+(4+r.len*11+1+(7+r.len*23+1+(2+b))) ≤ allowance t n m D x.m h := by
    have y := v.width; unfold b allowance; omega
  refine Ensures.mono ?_ a
  unfold process
  refine Pulse.local_read ?_
  refine Pulse.fixed (getArea_value r x.m h) (getArea_time r x.m h) ?_
  refine conditional (touched_value r J (area x.m h)) (touched_time _ _ _) ?_ ?_
  · intro k
    refine Pulse.fixed (getPart_value r D (area x.m h)) (getPart_time _ _ _) ?_
    exact v.call k p z
  intro k
  exact ⟨⟨_,_,z.skip k⟩,by rw [ref_time]; unfold b; omega⟩

end
end FastLDMI.Tier.Tiny
