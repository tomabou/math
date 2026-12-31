import Rank2.Large.Near

/-! Joining the three colourings and certifying the coverage by their
unused labels. The first colour is the same in every configuration. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large

open Finset
variable {E : Type} [DecidableEq E] {G : Ground E} {S A B : Finset E}
  {n c η : ℕ} {I J : Fin n → Finset E}

/-- Glue a packing on a restriction and one on its contraction. -/
theorem Pack.glue (hi : Pack G A I) (hj : Pack (G.contract A) (S \ A) J) (ha : A ⊆ S) :
    Pack G S (fun i => I i ∪ J i) ∧
    total (fun i => I i ∪ J i) = total I + total J := by
  have dis (i j) : Disjoint (I i) (J j) := disjoint_sdiff.mono (hi.sub i) (hj.sub j)
  refine ⟨⟨fun i => union_subset ((hi.sub i).trans ha) ((hj.sub i).trans sdiff_subset),
    ?_,fun i => ((hi.good i).extend (hi.sub i) (hj.good i)).1⟩,?_⟩
  · intro i j hn
    exact disjoint_union_left.mpr
      ⟨disjoint_union_right.mpr ⟨hi.dis hn,dis _ _⟩,
       disjoint_union_right.mpr ⟨(dis _ _).symm,hj.dis hn⟩⟩
  · rw [total,total,total,← sum_add_distrib]
    exact sum_congr rfl fun i _ => card_union_of_disjoint (dis i i)

def more (I : Fin n → Finset E) : Fin (n+1) → Finset E := Fin.cases ∅ I

omit [DecidableEq E] in
@[simp] theorem more_zero (I : Fin n → Finset E) : more I 0 = ∅ := rfl

omit [DecidableEq E] in
@[simp] theorem more_succ (I : Fin n → Finset E) (i : Fin n) : more I i.succ = I i := by
  simp [more]

omit [DecidableEq E] in
@[simp] theorem total_more (I : Fin n → Finset E) : total (more I) = total I := by
  simp [total,Fin.sum_univ_succ]

theorem Pack.more (hi : Pack G S I) : Pack G S (Large.more I) := by
  constructor
  · intro i
    cases i using Fin.cases <;> simp [hi.sub]
  · intro i j
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp
    exact fun hn => hi.dis hn
  · intro i
    cases i using Fin.cases <;> simp [hi.good]

def skip (H : Fin (n+1) → Finset E) (i : Fin (n+1)) : Fin n → Finset E :=
  fun j => H (i.succAbove j)

theorem Pack.skip {H : Fin (n+1) → Finset E} (hi : Pack G A H) (i : Fin (n+1)) :
    Pack G A (Large.skip H i) :=
  ⟨fun _ => hi.sub _,fun hn => hi.dis (Fin.succAbove_right_injective.ne hn), fun _ => hi.good _⟩

omit [DecidableEq E] in
theorem total_skip (H : Fin (n+1) → Finset E) (i : Fin (n+1)) :
    total H = (H i).card + total (skip H i) :=
  Fin.sum_univ_succAbove _ i

variable {H : Fin (c+2) → Finset E} {T : Fin (c+1) → Finset E} {D : Fin c → Finset E}

structure Pieces (G : Ground E) (S A B : Finset E) (η : ℕ)
    (H : Fin (c+2) → Finset E) (T : Fin (c+1) → Finset E) (D : Fin c → Finset E) : Prop where
  inner : A ⊆ B
  outer : B ⊆ S
  hp : Pack G A H
  tp : Pack (G.contract A) (B \ A) T
  dp : Pack (G.contract B) (S \ B) D
  hl : (c+2)*G.r A ≤ total H + 2*η
  tl : ∀ J : Fin (c+1) → Finset E, Pack (G.contract A) (B \ A) J → total J ≤ total T + η
  dl : (S \ B).card ≤ total D + η

def first (H : Fin (c+2) → Finset E) (T : Fin (c+1) → Finset E) := H 0 ∪ T 0

def config (H : Fin (c+2) → Finset E) (T : Fin (c+1) → Finset E) (D : Fin c → Finset E)
    (i j : Fin (c+1)) := skip H i.succ j ∪ T j ∪ more D j

@[simp] theorem config_first (i : Fin (c+1)) : config H T D i 0 = first H T := by
  simp [config,first,skip]

namespace Pieces

theorem combine (p : Pieces G S A B η H T D) (i : Fin (c+1)) :
    Pack G S (config H T D i) ∧
    total (config H T D i) = total (skip H i.succ) + total T + total D := by
  obtain ⟨hm,em⟩ := (p.hp.skip i.succ).glue p.tp p.inner
  obtain ⟨ho,eo⟩ := hm.glue p.dp.more p.outer
  rw [total_more,em] at eo
  exact ⟨ho,eo⟩

theorem first_le (p : Pieces G S A B η H T D) : first H T ⊆ B :=
  union_subset ((p.hp.sub 0).trans p.inner) ((p.tp.sub 0).trans sdiff_subset)

theorem first_good (p : Pieces G S A B η H T D) : G.Good (first H T) := by
  simpa only [config_first] using (p.combine 0).1.good 0

theorem first_rank (p : Pieces G S A B η H T D) : G.r A ≤ (H 0).card + 2*η := by
  have hl : total (skip H 0) ≤ (c+1)*G.r A := by
    have h := (p.hp.skip 0).weak A
    simpa [cut] using h
  have ht := p.hl
  rw [total_skip H 0] at ht
  rw [Nat.add_mul] at hl ht
  omega

theorem projected_rank (p : Pieces G S A B η H T D) :
    (G.contract (first H T)).r A ≤ 2*η := by
  have h := G.contract_anti (show H 0 ⊆ first H T from subset_union_left) A
  have he := G.contract_add (H 0) A
  rw [union_eq_right.mpr (p.hp.sub _),p.hp.good] at he
  have := p.first_rank
  omega

theorem unused (p : Pieces G S A B η H T D) (i : Fin (c+1)) :
    Disjoint (H i.succ) (used (config H T D i)) := by
  apply disjoint_left.mpr
  intro x hx ht
  obtain ⟨j,hj⟩ := mem_used.mp ht
  rcases mem_union.mp hj with h|h
  · rcases mem_union.mp h with h|h
    · exact disjoint_left.mp (p.hp.dis (Fin.succAbove_ne i.succ j)) h hx
    · exact (mem_sdiff.mp (p.tp.sub _ h)).2 (p.hp.sub _ hx)
  · exact (mem_sdiff.mp (p.dp.more.sub _ h)).2 (p.inner (p.hp.sub _ hx))

theorem cover (p : Pieces G S A B η H T D) :
    A \ H 0 = univ.biUnion (fun i : Fin (c+1) => A \ used (config H T D i)) := by
  ext x
  constructor
  · intro hx
    obtain ⟨hA,h0⟩ := mem_sdiff.mp hx
    apply mem_biUnion.mpr
    by_cases hh : ∃ i : Fin (c+1), x ∈ H i.succ
    · obtain ⟨i,hi⟩ := hh
      exact ⟨i,mem_univ _,mem_sdiff.mpr ⟨hA,disjoint_left.mp (p.unused i) hi⟩⟩
    · refine ⟨0,mem_univ _,mem_sdiff.mpr ⟨hA,?_⟩⟩
      intro he
      obtain ⟨j,hj⟩ := mem_used.mp he
      rcases mem_union.mp hj with h|h
      · rcases mem_union.mp h with h|h
        · have he : ∀ l, x ∉ H l := by
            intro l
            cases l using Fin.cases
            · exact h0
            · exact fun hl => hh ⟨_,hl⟩
          exact he _ h
        · exact (mem_sdiff.mp (p.tp.sub _ h)).2 hA
      · exact (mem_sdiff.mp (p.dp.more.sub _ h)).2 (p.inner hA)
  · intro hx
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
    obtain ⟨ha,hno⟩ := mem_sdiff.mp hi
    refine mem_sdiff.mpr ⟨ha,fun hh => hno (mem_used.mpr ⟨0,?_⟩)⟩
    rw [config_first]
    exact mem_union.mpr (.inl hh)

variable [Fintype E]

theorem near_cap (p : Pieces G S A B η H T D) (i : Fin (c+1)) :
    cap G S (c+1) ≤ total (config H T D i) + 4*η := by
  have hc := cap_split G S A B (c+1)
  obtain ⟨J,hj,he⟩ := cap_witness (G.contract A) (B \ A) (c+1)
  have ht := p.tl J hj
  have hd := p.dl
  have hs := G.mono (p.hp.sub i.succ)
  rw [p.hp.good] at hs
  have hh := p.hl
  rw [total_skip H i.succ] at hh
  rw [Nat.add_mul] at hc hh
  rw [(p.combine i).2]
  omega

end Pieces

theorem pieces_of_near {I : Fin c → Finset E} {J : Fin (c+2) → Finset E}
    {U Z : Finset E} (hl : Near G S η I B) (hr : Near G S η J U)
    (hm : Near (G.contract (B ∩ U)) (B \ (B ∩ U)) η T Z) :
    ∃ D : Fin c → Finset E, Pieces G S (B ∩ U) B η (fun i => J i ∩ (B ∩ U)) T D := by
  obtain ⟨D,hd,_,he⟩ := thin_cover hl
  exact ⟨D,inter_subset_left,hl.subset,hr.feasible.inside _,hm.feasible,hd,
    dense_cover hl hr,fun _ h => (h.weak Z).trans hm.gap,he⟩

end Rank2.Large

