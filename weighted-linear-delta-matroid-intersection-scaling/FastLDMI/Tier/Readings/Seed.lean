import FastLDMI.Tier.Readings.Sweep

/-! # Initial row keys and the one-per-coordinate candidate list -/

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

variable {b₂ b₃ : Desk V K}

def reserve (v : Axis V) (σ : V → V) :=
  Rectangular.indices v fun i => do
    let j ← Pulse.read σ i
    equal v i j

theorem reserve_val (v : Axis V) (σ : V → V) :
    (reserve v σ).val = v.indices.filter fun i => σ i = i := by
  simp only [reserve,Rectangular.indices_val,bind_val,Pulse.read,equal,eq_comm]

theorem reserve_cost (v : Axis V) (σ : V → V) : (reserve v σ).time ≤ 8+v.len*38 :=
  Rectangular.indices_time v (n:=7) (fun _ => le_rfl)

def diagonal (K : Type) [Field K] (v : Axis V) :=
  fill v v fun i j => do
    let d ← equal v i j
    test d (fun _ => ref (1:K)) (fun _ => ref 0)

theorem diagonal_val (K : Type) [Field K] (v : Axis V) :
    (diagonal K v).val = (1:Matrix V V K) := by
  ext i j
  simp only [diagonal,fill_val,of_apply,bind_val,equal,test_val,decide_eq_true_eq,ref_val,one_apply]

theorem diagonal_cost (K : Type) [Field K] (v : Axis V) :
    (diagonal K v).time ≤ 6+v.len*(8+v.len*11) := by
  apply fill_time (n:=7)
  intro i j
  simp only [bind_time,equal,test_time,ref_time,ite_self]
  decide

def cuts (l : List V) (r : Moment V) := roll l (fun i => ref (Cut.mk i r)) [] Pulse.cons

theorem cuts_val (l : List V) (r : Moment V) :
    (cuts l r).val = l.map fun i => (Cut.mk i r) := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.map_cons,← ih];rfl

theorem cuts_time (l : List V) (r : Moment V) :
    (cuts l r).time ≤ 3+l.length*12 :=
  roll_le l (n:=1) (m:=5) _ _ (fun _ => le_rfl) (fun _ _ => le_rfl)

def startAt (v : Axis V) (y : Traverse.State V K) := do
  let u ← ref y.toStripe
  let g ← ref u.m
  let q ← ref u.q
  let n ← ref (0:ℕ)
  let p ← tab v ref
  let r ← ref (Moment.mk n g q p)
  let l ← ref v.indices
  let t ← cuts l r
  ref (Agenda.mk r t)

theorem startAt_val (v : Axis V) (y : Traverse.State V K) :
    (startAt v y).val = Chronology.base v.indices y.m y.q := by
  simp only [startAt,bind_val,ref_val,cuts_val]
  rfl

theorem startAt_time (v : Axis V) (y : Traverse.State V K) :
    (startAt v y).time ≤ 24+v.len*17 := by
  have u := tab_le v (p:=ref) (n:=1) (fun _ => le_rfl)
  have w := cuts_time v.indices (Moment.mk 0 y.m y.q (tab v ref).val)
  simp only [startAt,bind_time,ref_time,ref_val]
  unfold Axis.len at *
  linarith
end
end FastLDMI.Tier.Readings
