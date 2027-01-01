import FastLDMI.Tier.Expose.Finish

/-! # Partial binary restoration history and immutable reading slots -/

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


structure Booklet (V K : Type) where
  matrix : Matrix V V K
  pool : List V
  axis : V → V

structure Assigned (σ : V → V) (b : Booklet V K) (r : Moment V) (G : Point V K) : Prop where
  labels : r.key = G.m
  prices : r.price = G.q
  rows : ∀ i, σ i ≠ i → ∀ j, σ j ≠ j → b.matrix (r.rows i) j = G.A i j
  owned : ∀ i, σ i ≠ i → b.axis (r.rows i) = i
  fixed : ∀ i, σ i ≠ i → r.rows i ∉ b.pool

structure Kept (b c : Booklet V K) : Prop where
  stored : ∀ i, i ∉ b.pool → ∀ j, c.matrix i j = b.matrix i j
  owned : ∀ i, i ∉ b.pool → c.axis i = b.axis i
  fixed : ∀ i, i ∉ b.pool → i ∉ c.pool

variable {b₀ b₁ : Booklet V K}

theorem kept (b : Booklet V K) : Kept b b :=
  ⟨fun _ _ _ => rfl,fun _ _ => rfl,fun _ h => h⟩

theorem Assigned.next (d : Assigned σ b₀ r G) (v : Kept b₀ b₁) :
    Assigned σ b₁ r G :=
  ⟨d.labels,d.prices,fun i h j z => (v.stored _ (d.fixed i h) _).trans (d.rows i h j z),
    fun i h => (v.owned _ (d.fixed i h)).trans (d.owned i h),fun i h => v.fixed _ (d.fixed i h)⟩

structure Ledger (s : ℕ) (σ : V → V) (y : Traverse.State V K) (X : Matrix V V K)
    (b : Booklet V K) (T : Agenda V) (G : Point V K) : Prop where
  last : Assigned σ b T.last G
  leaves : ∀ i, ∃ e ∈ T.choices, e.tick.index = 0 ∧ e.head = i
  history : ∃ w : ℕ → Point V K, w 0 = origin (blank y) ∧ w T.last.index = G ∧
    (∀ t, t ≤ T.last.index → Prefix (blank y) σ X (w t)) ∧
    (∀ t, t ≤ T.last.index → Drift y.q (w t) s) ∧
    (∀ a b, a ≤ b → b ≤ T.last.index → After σ X (w a) (w b)) ∧
    (∀ e ∈ T.choices, e.tick.index ≤ T.last.index ∧ Assigned σ b e.tick (w e.tick.index)) ∧
    (∀ t, t+1 ≤ T.last.index → Binary T.choices (t+1) (w t).m (w (t+1)).m)

theorem Assigned.recorded (z : Assigned σ b₀ r (w r.index)) (e : r.index ≤ n)
    (d : ξ.mate = σ) (u : ξ.reads = b₀.matrix) :
    Recorded ξ w b₀.axis n r := by
  refine ⟨e,z.labels,z.prices,?_,?_⟩
  · rw [d,u];exact z.rows
  rw [d];exact z.owned

theorem Ledger.done (d : Ledger s σ y X b₀ T G) (a : ξ.mate = σ)
    (z : ξ.reads = b₀.matrix) (u : ξ.low = blank y) (p : ξ.top = G) (r : ξ.cross = X) :
    Nonempty (Sequence ξ s T) := by
  obtain ⟨w,w₀,w₁,c,t,e,m,n⟩ := d.history
  have f := d.last
  rw [← w₁] at f
  refine ⟨w,b₀.axis,?_,?_,?_,?_,?_,f.recorded le_rfl a z,?_,d.leaves,n⟩
  · rw [u,w₀]
  · rw [p,w₁]
  · rw [u,a,r];exact c
  · rw [u];exact t
  · rw [a,r];exact e
  exact fun i h => (m i h).2.recorded (m i h).1 a z
end
end FastLDMI.Tier.Chronology
