import FastLDMI.Arms.Pierce

/-! # Rank-one separation by an active source component -/
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms
open Polar Scan

variable {V I K : Type} [Fintype V] [DecidableEq V] [Field K] {h : V → V}
    {B : Matrix V V K} {s t : Finset V} {X : I → Site V K} {D : Finset I}
    {f r u : V → K} {i : I} {p q j : V} {x : Site V K}

theorem Site.Active.off_of (a : x.Active h B) (m : ∀ v, x.inside v → r ⬝ᵥ v = 0) :
    x.off r := by
  intro j n
  let v := Star.unitVec K j - x.normal j • Star.unitVec K x.pivot
  have g : x.inside v := by
    refine ⟨fun k l => ?_,?_⟩
    · have y : j ≠ k := fun e => l (e ▸ n)
      have z : x.pivot ≠ k := fun e => l (e ▸ a.mem)
      simp [v,Ne.symm y,Ne.symm z]
    unfold v; rw [dotProduct_sub,dotProduct_smul,Star.dot_unit,Star.dot_unit,a.one,
      smul_eq_mul,mul_one,sub_self]
  have z := m v g
  unfold v at z; rw [dotProduct_sub,dotProduct_smul,Star.dot_unit,Star.dot_unit,
    smul_eq_mul,sub_eq_zero,mul_comm] at z
  exact z

theorem Site.Active.cut (a : x.Active h B) (alt : Alt B)
    (d : Disjoint x.zone t)
    (m : ∀ j ∈ t, ∀ v, x.inside v → (B *ᵥ v) j = 0) :
    Cross B x.zone t x.normal (B x.pivot) := by
  refine ⟨d,?_⟩
  intro p n q y
  have g := a.off_of (r := B q) (m q y) p n
  rw [alt.skew p q,g,alt.skew q x.pivot,neg_mul,neg_neg,mul_comm]

namespace Survey
variable (w : Survey h B s f X D)
include w

omit [DecidableEq V] in
theorem zero_out (m : i ∈ D) (j : V) (n : j ∈ s) (l : j ∉ (X i).zone)
    (a : ∀ k ∈ D, j ∈ (X k).zone → ¬arc B X k i) :
    ∀ v, (X i).inside v → (B *ᵥ v) j = 0 := by
  intro v e
  by_cases p : dark X D j
  · exact w.vanish j n p _ m v e
  unfold dark at p; push Not at p
  obtain ⟨k,g,y⟩ := p
  have d : k ≠ i := fun z => l (z ▸ y)
  exact (w.orth i m k g d.symm).missed (fun z => a k g y ⟨d,z⟩) e y

theorem split_at (m : i ∈ D) (d : Disjoint (X i).zone t)
    (u : t ⊆ s) (a : ∀ k ∈ D, ¬Disjoint (X k).zone t → ¬arc B X k i) :
    Cross B (X i).zone t (X i).normal (B (X i).pivot) := by
  apply (w.active i m).cut w.clean.alt d
  intro j n
  exact w.zero_out m j (u n) (disjoint_left.mp d.symm n)
    (fun k r p => a k r (not_disjoint_iff.mpr ⟨j,p,n⟩))

omit [DecidableEq V] in
theorem touched (a : ∃ j ∈ s, f j ≠ 0) : D.Nonempty := by
  obtain ⟨j,n,k⟩ := a
  by_contra! empty
  exact k (w.off _ n (by simp [dark,empty]))

end Survey

structure Side (h : V → V) (B : Matrix V V K) (s u : Finset V) : Prop where
  proper : u ⊂ s
  nonempty : u.Nonempty
  whole : Whole h u
  split : ∃ f g, Cross B u (s \ u) f g

theorem side_from (c : Clean h B s) (m : p ∈ s) (n : h q = h p) (d : q ≠ p)
    (w : Survey h B (s \ {p,q}) (B p) X D)
    (e : i ∈ D) (l : ∀ k ∈ D, ¬arc B X k i) :
    Side h B s (X i).zone := by
  have g := w.active _ e
  have y := w.sub _ e
  have sub := y.trans sdiff_subset
  refine ⟨⟨sub,fun z => (mem_sdiff.mp (y (z m))).2 (by simp)⟩,⟨_,g.mem⟩,
    g.whole,_,_,g.cut c.alt disjoint_sdiff_self_right ?_⟩
  intro j z v k
  have u := (mem_sdiff.mp z).1
  by_cases bp : j = p
  · subst j; exact (w.source _ e).silent k
  by_cases bq : j = q
  · subst j
    have r : (X i).off (B q) := by
      by_contra bad
      exact c.no_through m n d ((w.exact _).mpr ⟨i,e,bad⟩)
    exact r.silent k
  exact w.zero_out e _ (mem_sdiff.mpr ⟨u,by simp [bp,bq]⟩) (mem_sdiff.mp z).2
    (fun k r _ => l k r) v k

theorem side_isolated (c : Clean h B s) (m : p ∈ s) (n : h q = h p) (d : q ≠ p)
    (a : ∀ j ∈ s \ {p,q}, B p j = 0) (g : 2 < s.card) :
    Side h B s {p,q} := by
  refine ⟨⟨insert_subset m (singleton_subset_iff.mpr (c.whole p m q n)),?_⟩,
    ⟨p,by simp⟩,c.binary.double n d,Star.unitVec K q,B q,
    disjoint_sdiff_self_right,?_⟩
  · intro l
    have z := card_le_card l
    rw [card_insert_of_notMem (by simp [Ne.symm d]),card_singleton] at z
    omega
  intro i k j u
  rcases mem_insert.mp k with rfl|r
  · simp [a _ u,d]
  rw [mem_singleton.mp r];simp

end FastLDMI.Arms
