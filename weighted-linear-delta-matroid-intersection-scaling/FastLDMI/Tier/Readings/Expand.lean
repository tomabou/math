import FastLDMI.Tier.Readings.Product

/-! # Refreshing a support list only at a touched column -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Readings
open Polar Bundle Arbor Motion Port Sectional Traverse Expose WeakPrice Balance Chronology Pulse
noncomputable section
variable {V U W K : Type} [DecidableEq V] [Fintype V] [Field K]
  [DecidableEq W] [Fintype W] [DecidableEq U] [Fintype U]
  {P Q : Book V K} {Y Z : Bin V K} {L M N : Polar.Change V K}
  {X A B : Matrix V V K} {x y : Traverse.State V K} {c d : V → Prop} {h i j : V}
  {q : V → ℤ} {e : U → V} {C D J : Finset V}
  {m n a b s R : ℕ} {δ l : ℤ} {s₀ : Traverse.Entry V K}
  {v : Axis V} {u : Store V K} {z : Traverse.View V K} {f : V → K}
  {r t : Balance.Moment V} {j₀ : Balance.Cut V} {E : List (Balance.Cut V)}
  {σ τ₀ : V → V} {p : V → ℤ} {w : ℕ → Point V K} {G H : Point V K}
  {O : Matrix V V K} {c₀ : V → Twig V K} {u₀ : Bed V K} {es : List (Traverse.Entry V K)}
  {g k τ : V → V} {T : Balance.Agenda V} {ξ : WeakPrice.Base V K}


variable {b₀ b₁ : Booklet V K}
  {χ : V → List V} {ds : List V} {T₀ : Agenda V}

def delete (v : Axis V) (h : V) (ds : List V) :=
  roll ds ref [] fun i l => do
    let t ← equal v i h
    test t (fun _ => ref l) fun _ => Pulse.cons i l

theorem delete_time (v : Axis V) (h : V) (ds : List V) :
    (delete v h ds).time ≤ 3+ds.length*20 := by
  apply roll_le (n:=1) (m:=13) _ _ _ (fun _ => le_rfl)
  intro i l
  simp only [bind_time,equal,test_time,ref_time,Pulse.cons]
  split <;> decide

theorem delete_val (v : Axis V) (h : V) (ds : List V) :
    (delete v h ds).val = ds.filter fun i => decide (i ≠ h) := by
  rw [delete,roll_val]
  simp only [bind_val,ref_val,equal,test_val,decide_eq_true_eq,Pulse.cons]
  induction ds with
  | nil => rfl
  | cons i ds ih =>
    by_cases u : i = h <;> simp [u,ih]

def entries (v : Axis V) (e : Traverse.Entry V K) (χ : V → List V) (j : V) := do
  let s ← ref e.item
  let D ← ref s.scope
  let t ← bit D j
  let l ← Pulse.read χ j
  test t (fun _ => do
    let h ← ref e.origin
    let a ← delete v h l
    Pulse.cons h a) fun _ => ref l

theorem entries_val (v : Axis V) (e : Traverse.Entry V K) (χ : V → List V) :
    (tab v (entries v e χ)).val = expand χ e := by
  ext i : 1
  simp only [tab_val,entries,bind_val,ref_val,Pulse.read,bit,test_val,decide_eq_true_eq,
    delete_val,Pulse.cons,expand,insertRow]

theorem entries_time (v : Axis V) (e : Traverse.Entry V K) (χ : V → List V)
    (b : (χ j).length ≤ s+1) :
    (entries v e χ j).time ≤ 32+(if j ∈ e.item.scope then (s+1)*28 else 0) := by
  simp only [entries,bind_time,ref_time,ref_val,Pulse.read,bit,test_time,decide_eq_true_eq,
    Pulse.cons]
  have u := delete_time v e.origin (χ j)
  split <;> omega

theorem fresh_time (e : Traverse.Entry V K) (g : V → V) (X : Matrix V V K)
    (χ : V → List V) (b : (χ j).length ≤ s+1) :
    (fresh e g X χ j).time ≤ 32+(if j ∈ e.item.scope then (s+1)*28 else 0) := by
  simp only [fresh,bind_time,ref_time,ref_val,Pulse.read,bit,test_time,decide_eq_true_eq]
  have u := dot_time e.item.row g X j (χ j)
  split <;> omega
end
end FastLDMI.Tier.Readings
