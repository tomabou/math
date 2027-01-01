import FastLDMI.Tier.Traverse.Run

/-! # Searching the large branches first -/

open Matrix Finset LDMI
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Focus
open Polar Arbor Unroll Inventory Pulse Traverse
noncomputable section
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K]
  {P P₀ : Book V K} {M N A : Polar.Change V K} {Y Z : Bin V K}
  {i j h : V} {l : ℤ} {f : V → K} {B : Bed V K} {c : V → Twig V K}
  {a b p q : ℕ}
  {x y : State V K} {t : Policy} {z : Traverse.View V K}
  {r : Axis V} {D : Disk V K} {v : Batch.Frame V K} {s : Traverse.Entry V K}
  {u : Store V K} {es : List (Traverse.Entry V K)}


def Wide (t : Policy) (x : State V K) (h : V) := t.threshold ≤ size (x.part h)

def visible (t : Policy) (x : State V K) : State V K := by
  classical
  exact { x with nodes := fun i => if Wide t x i then x.nodes i else .point }

def barred (t : Policy) (x : State V K) :=
  ∀ h l f B c, Pick t x h l f B c → ¬Wide t x h

def mask (r : Axis V) (t : Policy) (x : State V K) : Pulse (State V K) := do
  let m ← ref x.m
  let q ← ref x.q
  let n ← ref x.nodes
  let d ← ref x.depth
  let y ← ref x.bank
  let j ← ref t.threshold
  let b ← totals r m
  let p ← tab r fun i => do
    let s ← read b i
    let u ← Pulse.le j s
    test u (fun _ => read n i) (fun _ => ref .point)
  let a ← ref (Stripe.mk m q p)
  ref ⟨a,y,d⟩

omit [Field K] in
theorem mask_val (r : Axis V) (t : Policy) (x : State V K) :
    (mask r t x).val = visible t x := by
  classical
  simp only [mask,bind_val,ref_val,tab_val,totals_val,Pulse.read,Pulse.le,test_val,
    decide_eq_true_eq,visible,Wide,State.part]
  congr 2
  ext i
  split <;> split <;> first | rfl | contradiction

omit [Fintype V] [Field K] in
theorem mask_time (r : Axis V) (t : Policy) (x : State V K) :
    (mask r t x).time ≤ 48 + r.len*52 := by
  have b := totals_time r x.m
  have z : ∀ m : V → ℕ, (tab r fun i => do
      let s ← read m i
      let u ← Pulse.le t.threshold s
      test u (fun _ => read x.nodes i) (fun _ => ref .point)).time ≤ 4+r.len*(14+4) := by
    intro m
    refine tab_le r (n:=14) ?_
    intro i
    simp only [bind_time,test_time,Pulse.read,Pulse.le,ref_time]
    split <;> decide
  simp only [mask,bind_time,ref_time,ref_val]
  have w := z (totals r x.m).val
  omega

theorem masked (t : Policy) (x : State V K) (h : V) (l : ℤ) (f : V → K)
    (B : Bed V K) (c : V → Twig V K) :
    Pick t (visible t x) h l f B c ↔ Pick t x h l f B c ∧ Wide t x h := by
  classical
  constructor
  · intro e
    have g := e.tag
    simp only [visible] at g
    split at g
    · exact ⟨⟨e.fixed,g,e.allowed⟩,by assumption⟩
    contradiction
  rintro ⟨e,w⟩
  exact ⟨e.fixed,by simp only [visible,if_pos w,e.tag],e.allowed⟩


end
end FastLDMI.Tier.Focus
