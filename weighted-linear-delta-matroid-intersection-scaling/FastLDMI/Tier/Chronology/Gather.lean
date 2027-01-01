import FastLDMI.Tier.Chronology.Scan

/-! # End of the binary gathering pass -/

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

theorem progress (d : Rolling s σ y X A g k h q b₀ T)
    (p : Bridge s σ y X A g k h q) (v : Axis V)
    (b : ∀ i, i ∈ D ↔ k i = h) (l : List V) :
    let W := (walk (step v D h) T l).val
    Rolling s σ y X A g k h q b₀ W ∧ Merges T.last.key W.last.key ∧
      (∀ i ∈ l, i ∈ D → W.last.key i = W.last.key h) ∧
      W.choices.length + rank W ≤ T.choices.length + rank T := by
  induction l generalizing T with
  | nil => exact ⟨d,fun _ _ e => e,fun _ a => (List.not_mem_nil a).elim,le_rfl⟩
  | cons i l ih =>
    obtain ⟨a,u,y,w⟩ := step_progress d p v b i
    obtain ⟨d₀,u₀,y₀,w₀⟩ := ih a
    refine ⟨d₀,fun _ _ e => u₀ (u e),?_,w₀.trans w⟩
    intro j m t
    rcases List.mem_cons.mp m with rfl|k
    · exact u₀ (y t)
    exact y₀ j k t

def gather (v : Axis V) (D : Finset V) (h : V) (T : Agenda V) := do
  let l ← ref v.indices
  walk (step v D h) T l

theorem gather_time (v : Axis V) (D : Finset V) (h : V) (T : Agenda V) :
    let w := gather v D h T
    w.time + rank w.val*duty v.len ≤ 5+v.len*39+rank T*duty v.len := by
  have e := paid v D h T v.indices
  simp only [gather,bind_val,bind_time,ref_val,ref_time,Axis.len]
  dsimp only [Axis.len] at e
  omega

structure Gathered (s : ℕ) (σ : V → V) (y : Traverse.State V K) (X A : Matrix V V K)
    (g k : V → V) (h : V) (q : V → ℤ) (b : Booklet V K) (T : Agenda V) : Prop extends
    Rolling s σ y X A g k h q b T where
  last : Merges k T.last.key

theorem Gathered.rank_eq (d : Gathered s σ y X A g k h q b₀ T) : rank T = count k :=
  le_antisymm (count_mono d.last) (count_mono d.mid.next)

theorem gather_ok (d : Ledger s σ y X b₀ T G)
    (p : Bridge s σ y X G.A G.m k h G.q) (v : Axis V)
    (b : ∀ i, i ∈ D ↔ k i = h) :
    let W := (gather v D h T).val
    Gathered s σ y X G.A G.m k h G.q b₀ W ∧
      W.choices.length + rank W ≤ T.choices.length + rank T := by
  obtain ⟨a,_,r,u⟩ := progress (begin_roll d p) p v b v.indices
  exact ⟨⟨a,a.mid.finished p.family (fun i t => r i (v.contains i) ((b i).mpr t))⟩,u⟩
end
end FastLDMI.Tier.Chronology
