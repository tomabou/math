import NR15.Flag.Pipe

/-! Reappearance at a nonconsecutive time necessitates survival
through the previous slot. This also rules out all phantom births. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Pipe
open NR53 NR15.Run Finset Numerical Bundle Script
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n m s t q i j k a b r : ℕ} {u : Bool}
    {A : Mem (Act F)} {U V : Mem Packet} {h d w : ℕ → ℕ}
    {Z : ℕ → Finset ℕ} {X : Track F}

variable (p : Coherent u n A U V h d w Z)
    (segment : a + X.1 ≤ n) (align : ∀ t < X.1, X.2 t = A (a+t))
    (inj : ∀ l < n, Set.InjOn (name (V l)) (range (Bundle.count (V l))))


include p
theorem previous (c : k < t) (b : t < n) (g : Script.marked (A k) i) (f : Script.marked (A t) i) :
    Script.marked (A (t-1)) i := by
  by_cases v : k=t-1
  · rw [← v]; exact g
  have e := ((p.flow k (by omega)).after _ g).2
  have y := p.rising k (t-1) (by omega) (by omega)
  have l : i < d (t-1) := (e.trans_le y).trans_le (p.order _ (by omega))
  have o : i < h t := l.trans_le (p.rising _ _ (by omega) b)
  exact (p.flow _ (by omega)).retain _ (past p _ b f o).2 l

include segment align inj in
theorem preserves : Preserves X := by
  refine ⟨fun t b => ?_,?_,?_⟩
  · rw [align t b]
    exact (p.flow _ (by omega)).listed
  · intro t b i j c e v
    rw [align _ b,← Nat.add_assoc] at c e ⊢
    rw [align _ (by omega)] at v
    exact stable p _ (by omega) c e v inj
  intro t b i z k c l
  apply z.2 (by omega)
  have e := z.1
  rw [align _ b] at e
  rw [align _ (by omega)] at l
  rw [align _ (by omega),show a+(t-1)=a+t-1 by omega]
  exact previous p (by omega) (by omega) l e

def births (u : Bool) (n : ℕ) (V : Mem Packet) (d : ℕ → ℕ) (Z : ℕ → Finset ℕ) :=
  (range n).biUnion fun t => Z t ∪ Bundle.fresh (V t) u (d t)

theorem known (b : t < n) (g : Script.marked (A t) i) : i ∈ births u n V d Z := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases v : h t ≤ i
    · obtain ⟨j,l⟩ := mem_pool.mp ((p.flow _ b).before _ g)
      exact mem_biUnion.mpr ⟨t,mem_range.mpr b,mem_union.mpr (.inl (p.new t b _ j l v))⟩
    obtain ⟨e,y⟩ := past p _ b g (lt_of_not_ge v)
    by_cases l : d (t-1) ≤ i
    · exact mem_biUnion.mpr ⟨t-1,mem_range.mpr (by omega),
        mem_union.mpr (.inr (mem_filter.mpr ⟨y,l⟩))⟩
    exact ih (t-1) (by omega) (by omega) ((p.flow _ (by omega)).retain _ y (lt_of_not_ge l))

end NR15.Flag.Ordered.Pipe
