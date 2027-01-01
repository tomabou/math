import FastLDMI.Tier.Readings.Columns

/-! # Sparse products use the latest row keys -/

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

def weight (f : V → K) (g : V → V) (X : Matrix V V K) (j i : V) := do
  let a ← Pulse.read f i
  let m ← Pulse.read g i
  let b ← Pulse.cell X m j
  fmul a b

def dot (f : V → K) (g : V → V) (X : Matrix V V K) (j : V) (ds : List V) :=
  roll ds (weight f g X j) 0 fadd

theorem dot_time (f : V → K) (g : V → V) (X : Matrix V V K) (j : V) (ds : List V) :
    (dot f g X j ds).time ≤ 3+ds.length*28 :=
  roll_le (n:=19) (m:=3) _ _ _ (fun _ => le_rfl) (fun _ _ => le_rfl)

theorem dot_val (f : V → K) (g : V → V) (X : Matrix V V K) (j : V) (u : ds.Nodup) :
    (dot f g X j ds).val = ∑ i ∈ ds.toFinset, f i * X (g i) j := by
  rw [List.sum_toFinset _ u]
  induction ds with
  | nil => rfl
  | cons i ds ih =>
    rw [List.map_cons,List.sum_cons,← ih (List.nodup_cons.mp u).2]
    rfl

theorem product (a₀ : Assigned P.mate b₀ r G)
    (u : Sparse es χ G.A) (o : Opens s a b P x L h l z N)
    (d : P.mate j ≠ j) :
    let e := write x h l z
    (dot e.item.row r.rows b₀.matrix j (χ j)).val = (F e * G.A) e.origin j := by
  dsimp only
  rw [dot_val _ _ _ _ (u.unique _),Matrix.mul_apply,F,fan,updateRow_self]
  refine (sum_congr rfl (g:=fun i => (write x h l z).item.row i * G.A i j) ?_).trans ?_
  · intro i _
    dsimp only
    by_cases t : x.m i = h
    · rw [a₀.rows _ (o.link.ordinary _ t) _ d]
    rw [show (write x h l z).item.row i = 0 from if_neg t,zero_mul,zero_mul]
  apply sum_subset (subset_univ _)
  intro i _ n
  rw [show G.A i j = 0 from by_contra fun p => n (List.mem_toFinset.mpr (u.complete i j p)),
    mul_zero]

def fresh (e : Traverse.Entry V K) (g : V → V) (X : Matrix V V K)
    (χ : V → List V) (j : V) := do
  let s ← ref e.item
  let D ← ref s.scope
  let t ← bit D j
  test t (fun _ => do
    let f ← ref s.row
    let l ← Pulse.read χ j
    dot f g X j l) fun _ => ref 0

theorem fresh_val (a₀ : Assigned P.mate b₀ r G) (u : Sparse es χ G.A)
    (o : Opens s a b P x L h l z N) (d : P.mate j ≠ j)
    (v : Aligned (descend x h l z).m G.A) :
    let e := write x h l z
    (fresh e r.rows b₀.matrix χ j).val = (F e * G.A) e.origin j := by
  simp only [fresh,bind_val,ref_val,bit,test_val,decide_eq_true_eq,Pulse.read]
  split
  · exact product a₀ u o d
  next w => exact (outside o v w).symm
end
end FastLDMI.Tier.Readings
