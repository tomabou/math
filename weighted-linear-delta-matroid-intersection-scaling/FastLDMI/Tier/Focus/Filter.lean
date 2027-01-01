import FastLDMI.Tier.Focus.Bounds
import FastLDMI.Tier.Stream.Expand
import FastLDMI.Pulse.Sum

/-! # Emitting just the large jobs without renumbering auxiliary slots -/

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

open Stream Material MM MM.Schur Polar.Frontier TimeSplit Sweep
variable {m n k H : ℕ} {e : V ≃ Fin m} {w : Fin n}
  {G : Sq K (m+n)} {xs ys : Material.Program K (m+n)}
  {F : Jobs V K k} {i₀ j₀ : Fin k}
  {ε C : ℝ} {d : Bank} {u₀ M₀ : ℕ} {R : Matrix V V K}


def upper (t : Policy) (r : Axis V) (e : V ≃ Fin m) (F : Jobs V K k) :
    (j : ℕ) → j ≤ k → Queue K m k
  | 0,_ => []
  | j+1,h => (if big t (F ⟨j,h⟩) then slice r e F ⟨j,h⟩ else []) ++
      upper t r e F j (Nat.le_of_succ_le h)

def testBig (r : Axis V) (t : Policy) (s : Traverse.Entry V K) := do
  let b ← ref s.item
  let c ← ref b.scope
  let d ← sumOn r c fun _ => ref 1
  let h ← ref t.threshold
  Pulse.le h d

omit [Field K] [Fintype V] in
theorem testBig_val (r : Axis V) (t : Policy) (s : Traverse.Entry V K) :
    (testBig r t s).val ↔ big t s := by
  simp [testBig,bind_val,ref_val,sumOn_val,Pulse.le,big]

omit [Field K] [Fintype V] in
theorem testBig_time (r : Axis V) (t : Policy) (s : Traverse.Entry V K) :
    (testBig r t s).time ≤ 20+r.len*17 := by
  simp only [testBig,bind_time,ref_time,ref_val,Pulse.le]
  have e := sumOn_le r s.item.scope (f:=fun _ => ref 1) (n:=1) (fun _ => le_rfl)
  omega

def issue (t : Policy) (r : Axis V) (e : V ≃ Fin m) (F : Jobs V K k)
    (i : Fin k) (tail : Queue K m k) := do
  let s ← read F i
  let b ← testBig r t s
  test b (fun _ => produce r e F i tail) (fun _ => ref tail)

def emitUpper (t : Policy) (r : Axis V) (e : V ≃ Fin m) (F : Jobs V K k) :=
  steps [] (issue t r e F) k le_rfl

omit [Fintype V] in
theorem emit_val (t : Policy) (r : Axis V) (e : V ≃ Fin m) (F : Jobs V K k) :
    (emitUpper t r e F).val = upper t r e F k le_rfl := by
  have a (j : ℕ) (h : j ≤ k) :
      (steps [] (issue t r e F) j h).val = upper t r e F j h := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [steps_succ _ _ (⟨j,h⟩ : Fin k)]
      simp only [issue,bind_val,test_val,testBig_val,Pulse.read,ref_val,produce_val,ih,upper]
      split <;> rfl
  exact a _ _


end
end FastLDMI.Tier.Focus
