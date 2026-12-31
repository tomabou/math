import Rank2.Internal.NajiRuns
/-! Prime extension forces both colors to occupy a single circular interval. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Naji
open scoped Classical
open Set
variable {V : Type} {E : V → V → Prop} {M : V → Prop} {p m : V → ℕ}
    {g : V → Bit} {i j k l : V} {c : Bit}

structure Agents (E : V → V → Prop) (M : V → Prop) (p m : V → ℕ)
    (g : V → Bit) (f : V → V) : Prop extends Oriented E M p m g where
  white : ∀ i, M (f i)
  self : ∀ i, M i → f i = i
  linked : ∀ i, ¬M i → Glue M p m g (g i) (p i) (select p m (f i) (g i))

theorem Oriented.agents (q : Oriented E M p m g) : ∃ f, Agents E M p m g f := by
  have he (i : V) : ∃ j : V, M j ∧ (M i → j = i) ∧
      (¬M i → Glue M p m g (g i) (p i) (select p m j (g i))) := by
    by_cases h : M i
    · exact ⟨i,h,fun _ => rfl,fun n => (n h).elim⟩
    · obtain ⟨j,hj,r⟩ := q.rep_outer h
      exact ⟨j,hj,fun hi => (h hi).elim,fun _ => r⟩
  choose f hf using he
  exact ⟨f,q,fun i => (hf i).1,fun i => (hf i).2.1,fun i => (hf i).2.2⟩

variable {f : V → V}

theorem Agents.step (q : Agents E M p m g f) (hi : ¬M i) (e : E i j) :
    Together M p m (f i) (f j) := by
  apply q.toOriented.together (c := g i) (q.white i) (q.white j)
  apply (q.linked i hi).symm.trans
  by_cases hj : M j
  · rw [q.self _ hj]
    exact q.glue_neighbor hi hj e
  · apply (q.glue_edge hi hj e).trans
    rw [q.mono i j hi hj e]
    exact q.linked j hj

theorem Agents.across (q : Agents E M p m g f) (h : ¬Together M p m (f i) (f j)) :
    E i j ↔ M i ∧ M j := by
  constructor
  · intro e
    exact ⟨Classical.byContradiction (fun hi => h (q.step hi e)),
      Classical.byContradiction (fun hj => h (q.step hj (q.prime.symm e)).symm)⟩
  · intro e
    rw [q.self i e.1,q.self j e.2] at h
    exact Classical.byContradiction fun he => h (q.far_pair e.1 e.2 he)

theorem Agents.unique (q : Agents E M p m g f) (h : ¬Together M p m (f i) (f j)) :
    ∀ a b, Together M p m (f a) (f b) → a = b := by
  intro a b e
  let D := {x | ¬Together M p m (f x) (f a)}
  have hh : D.Nonempty := by
    by_cases hi : Together M p m (f i) (f a)
    · exact ⟨j,fun hj => h (hi.trans hj.symm)⟩
    · exact ⟨i,hi⟩
  have sep (x y : V) (hx : x ∈ D) (hy : y ∉ D) : E x y ↔ M x ∧ M y :=
    q.across (fun s => hx (s.trans (of_not_not hy)))
  have sub : Dᶜ.Subsingleton := by
    refine q.firm D hh ?_
    intro x hx y hy e
    have ms := (sep x y hx hy).mp e
    exact ⟨ms.2,fun z hz mz => (sep x z hx hz).mpr ⟨ms.1,mz⟩⟩
  exact sub (fun h => h (Together.refl _ _ _ _)) (fun h => h e.symm)

theorem Agents.all (q : Agents E M p m g f) (i j : V) :
    Together M p m (f i) (f j) := by
  by_contra h
  have one := q.unique h
  have marked (x : V) : M x := by
    have he : f x = x := one (f x) x (by rw [q.self _ (q.white x)]; exact Together.refl _ _ _ _)
    exact he ▸ q.white x
  have complete (x y : V) (hxy : x ≠ y) : E x y :=
    (q.across (fun t => hxy (one x y t))).mpr ⟨marked x,marked y⟩
  have ne : i ≠ j := fun e => h (e ▸ Together.refl _ _ _ _)
  exact q.prime.twin ne (fun x xi xj => iff_of_true (complete i x xi.symm) (complete j x xj.symm))

theorem Oriented.all (q : Oriented E M p m g) (hi : M i) (hj : M j) :
    Together M p m i j := by
  obtain ⟨f,a⟩ := q.agents
  simpa only [a.self i hi,a.self j hj] using a.all i j

theorem Oriented.disjoint (q : Oriented E M p m g)
    {a b x y : ℕ} (ha : Paint M p m g 1 a) (hb : Paint M p m g 1 b)
    (hx : Paint M p m g 0 x) (hy : Paint M p m g 0 y) : chord a b x y = 0 := by
  have distinct {a x : ℕ} (ha : Paint M p m g 1 a) (hx : Paint M p m g 0 x) : a ≠ x :=
    fun he => one_ne_zero (q.unique ha (he.symm ▸ hx))
  obtain ⟨i,hi,ga⟩ := q.rep ha
  obtain ⟨j,hj,gb⟩ := q.rep hb
  obtain ⟨k,hk,gx⟩ := q.rep hx
  obtain ⟨l,hl,gy⟩ := q.rep hy
  have z : opp 0 = 1 := by decide
  have o : opp 1 = 0 := by decide
  rw [select_one] at ga gb
  rw [select_zero] at gx gy
  have ex := gx a b (z.symm ▸ ha) (z.symm ▸ hb)
  have ey := gy a b (z.symm ▸ ha) (z.symm ▸ hb)
  rw [chord,ex,ey,← chord]
  have ak := Paint.pivot hk p m g 0
  have al := Paint.pivot hl p m g 0
  rw [select_zero] at ak al
  rw [chord_switch (distinct ha ak) (distinct ha al) (distinct hb ak) (distinct hb al)]
  have ea := ga _ _ (o.symm ▸ ak) (o.symm ▸ al)
  have eb := gb _ _ (o.symm ▸ ak) (o.symm ▸ al)
  rw [chord,ea,eb,← chord]
  exact q.all hi hj k l hk hl

end Rank2.Internal.Naji
