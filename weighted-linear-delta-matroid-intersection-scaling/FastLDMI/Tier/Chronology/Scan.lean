import FastLDMI.Tier.Chronology.Rolling

/-! # Linear scan to enumerate old child groups with no duplication -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Chronology
open Polar Bundle Arbor Motion Port Sectional Traverse Expose WeakPrice Balance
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

open Pulse

def duty (n : ℕ) := 40+n*24

def step (v : Axis V) (D : Finset V) (h : V) (T : Agenda V) (i : V) := do
  let t ← bit D i
  test t (fun _ => do
    let r ← ref T.last
    let g ← ref r.key
    let a ← Pulse.read g i
    let b ← Pulse.read g h
    let d ← equal v a b
    test d (fun _ => ref T) (fun _ => join v T i h)) fun _ => ref T

theorem step_val (v : Axis V) (D : Finset V) (h : V) (T : Agenda V) (i : V) :
    (step v D h T i).val = if i ∈ D ∧ T.last.key i ≠ T.last.key h then next T i h else T := by
  simp only [step,bind_val,bit,test_val,ref_val,Pulse.read,equal,decide_eq_true_eq,join_val]
  split_ifs <;> first | rfl | tauto

theorem step_time (v : Axis V) (D : Finset V) (h : V) (T : Agenda V) (i : V) :
    (step v D h T i).time + rank (step v D h T i).val*duty v.len ≤ 32+rank T*duty v.len := by
  rw [step_val]
  simp only [step,bind_time,bind_val,bit,test_time,Pulse.read,ref_time,ref_val,equal,
    decide_eq_true_eq]
  by_cases u : i ∈ D
  · rw [if_pos u]
    by_cases d : T.last.key i = T.last.key h
    · rw [if_pos d,if_neg (fun z => z.2 d)];omega
    rw [if_neg d,if_pos ⟨u,d⟩]
    have p := Nat.mul_le_mul_right (duty v.len) (smaller d)
    rw [Nat.add_mul,one_mul] at p
    have w : (join v T i h).time ≤ duty v.len := join_time ..
    omega
  rw [if_neg u,if_neg (fun z => u z.1)];omega

theorem step_progress (d : Rolling s σ y X A g k h q b₀ T)
    (p : Bridge s σ y X A g k h q) (v : Axis V)
    (b : ∀ i, i ∈ D ↔ k i = h) (i : V) :
    let W := (step v D h T i).val
    Rolling s σ y X A g k h q b₀ W ∧ Merges T.last.key W.last.key ∧
      (i ∈ D → W.last.key i = W.last.key h) ∧
      W.choices.length + rank W ≤ T.choices.length + rank T := by
  rw [step_val]
  split
  next m =>
    refine ⟨d.next p ((b i).mp m.1),joined _ _ _,?_,?_⟩
    · intro _
      exact (show together T.last.key i h i = T.last.key h from if_pos rfl).trans
        (same_hub ..).symm
    change T.choices.length+1+_ ≤ _
    have := smaller m.2; omega
  next m =>
    exact ⟨d,fun _ _ v => v,fun t => by_contra fun a => m ⟨t,a⟩,le_rfl⟩

theorem paid (v : Axis V) (D : Finset V) (h : V) (T : Agenda V) (l : List V) :
    let w := walk (step v D h) T l
    w.time + rank w.val*duty v.len ≤ 3+l.length*39+rank T*duty v.len := by
  induction l generalizing T with
  | nil => simp [walk]
  | cons i l ih =>
    have u := step_time v D h T i
    have q := ih (step v D h T i).val
    simp only [walk,bind_time,bind_val,ref_time,ref_val,List.length_cons]
    dsimp only at q
    omega
end
end FastLDMI.Tier.Chronology
