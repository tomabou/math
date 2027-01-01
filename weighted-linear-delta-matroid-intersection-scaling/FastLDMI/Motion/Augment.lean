import FastLDMI.Forest.View

/-!
# The single-source problem for a simultaneous price change

For each moving terminal we add an artificial hub. Artificial indices
are allocated for all positions. Unused ones have no arms. The source
row is one on the artificial half and zero on the original half.
-/
open Matrix Finset Sum LDMI
open scoped Matrix symmDiff
namespace FastLDMI.Motion
open Polar Port Star Scan
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {m : V → V} {B : Matrix V V K} {t u J d : Finset V} {a i j : V}

def head (m : V → V) (t : Finset V) : H V → H V
  | inl i => if i ∈ t then inr i else inl (m i)
  | inr i => inr i

def extend (B : Matrix V V K) : Matrix (H V) (H V) K := fromBlocks B 0 0 0

def source (V K : Type) [Field K] : H V → K := Sum.elim 0 1

def problem (m : V → V) (B : Matrix V V K) (t : Finset V) : Data (H V) K :=
  ⟨head m t,extend B,source V K⟩

def Pivotable (m : V → V) (B : Matrix V V K) (t : Finset V) (a : V) : Prop :=
  a ∈ t ∧ ∃ b ∈ t, a ≠ b ∧ ∃ d, Distinct m d ∧ Reg B (spread m d ∪ {a,b})

structure Base (m : V → V) (B : Matrix V V K) (t : Finset V) : Prop where
  fix : ∀ i, m (m i) = m i
  alt : Alt B
  alone : Isolated id t m

omit [Fintype V] in
theorem Base.proper (w : Base m B t) : Proper (problem m B t) := by
  constructor
  · rintro (i|i)
    · change head m t (head m t (inl i)) = _
      by_cases h : i ∈ t
      · simp [head,h,problem]
      have n : m i ∉ t := fun e => h ((w.alone.only (m i) e i rfl).symm ▸ e)
      simp [head,h,n,problem,w.fix]
    rfl
  · constructor
    · rintro (i|i)
      · exact w.alt.diag i
      · rfl
    · rintro (i|i) (j|j)
      · exact w.alt.skew i j
      all_goals simp [problem,extend]

omit [DecidableEq V] in
theorem extend_mv (B : Matrix V V K) (x : H V → K) :
    extend B *ᵥ x = Sum.elim (B *ᵥ pos x) (0 : V → K) := by
  simp [extend,fromBlocks_mulVec,pos]

omit [DecidableEq V] in
theorem source_dot (x : H V → K) : source V K ⬝ᵥ x = ∑ i, mom x i := by
  simp [source,dotProduct,Fintype.sum_sum_type,mom]

theorem expose {D : Finset (H V)} (y : Distinct (head m t) D) :
    ∃ d u : Finset V, Distinct m d ∧ u ⊆ t ∧ Disjoint d t ∧
      spread (head m t) D = (spread m d ∪ u).disjSum u := by
  let d := univ.filter fun i => inl i ∈ D ∧ i ∉ t
  let u := t.filter fun i => inl i ∈ D
  have no (j) : inr j ∉ D := fun a => (distinct_iff.mp y).2 _ a a
  have val (i) : i ∈ d ↔ inl i ∈ D ∧ i ∉ t := by simp [d]
  have at' (i) : i ∈ u ↔ i ∈ t ∧ inl i ∈ D := by simp [u]
  refine ⟨d,u,distinct_iff.mpr ⟨?_,?_⟩,filter_subset _ _,disjoint_left.mpr ?_,?_⟩
  · intro x e i f h
    obtain ⟨a,p⟩ := (val x).mp e
    obtain ⟨b,q⟩ := (val i).mp f
    have v : head m t (inl x) = head m t (inl i) := by simp [head,p,q,h]
    exact inl.inj ((distinct_iff.mp y).1 a b v)
  · intro i e f
    obtain ⟨a,p⟩ := (val i).mp e
    exact (distinct_iff.mp y).2 _ a (by rw [head,if_neg p]; exact ((val _).mp f).1)
  · exact fun i h => ((val i).mp h).2
  · ext x
    rcases x with i|i
    · rw [spread_mem,inl_mem_disjSum,mem_union,spread_mem,val,at']
      constructor
      · rintro (⟨j,a,e⟩|a)
        · cases j with
          | inl j =>
            rw [head] at e
            split at e
            · contradiction
            exact Or.inl (Or.inl ⟨j,(val _).mpr ⟨a,by assumption⟩,inl.inj e⟩)
          | inr j => exact (no j a).elim
        by_cases g : i ∈ t
        · exact Or.inr ⟨g,a⟩
        · exact Or.inl (Or.inr ⟨a,g⟩)
      · rintro ((⟨j,y,rfl⟩|⟨y,_⟩)|⟨_,y⟩)
        · obtain ⟨a,p⟩ := (val _).mp y
          exact Or.inl ⟨_,a,by rw [head,if_neg p]⟩
        · exact Or.inr y
        · exact Or.inr y
    · rw [spread_mem,inr_mem_disjSum,at']
      constructor
      · rintro (⟨j,a,e⟩|a)
        · cases j with
          | inl j =>
            rw [head] at e
            split at e
            · obtain rfl := inr.inj e; exact ⟨by assumption,a⟩
            contradiction
          | inr j => exact (no j a).elim
        exact (no _ a).elim
      · rintro ⟨p,v⟩; exact Or.inl ⟨_,v,by rw [head,if_pos p]⟩

end FastLDMI.Motion
