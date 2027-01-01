import FastLDMI.Arms.Dag.Internal

/-! # One direction entering an ordinary coalition -/
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.Dag
open Col

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {M : I → Col I K} {x y z u v p : Col I K} {s t w A L : Finset I} {i j : I}

/-- Reachable using the first source alone. -/
def Ordinary (A : Finset I) (x : Col I K) := x.f ≠ 0 ∨ ∃ i ∈ A, x.r i ≠ 0

def Pure (x : Col I K) := x.f = 0 ∧ ∀ i, x.r i = 0

/-- The distinguished input is nonzero on the reachable rows outside
the group; it has no internal contacts. -/
structure Clan (M : I → Col I K) (A L s : Finset I) (p : Col I K) : Prop where
  subset : s ⊆ A
  ord : ∀ i ∈ s, Ordinary A (M i)
  ratio : ∀ i ∈ s, Ratio (L \ s) p (M i)
  reach : Ordinary A p
  off : ∀ i ∈ s, p.r i = 0

theorem Interior.start (r : A ⊆ L) (n : w ⊆ L \ s) (m : Ratio (L \ s) p x)
    (k : Ordinary A x) (z : ∀ i ∈ s, x.r i = 0) : Interior M w ∅ p x := by
  intro a b y j f e _ g
  have d : b = 0 := Col.ext f e (funext fun i => j i (notMem_empty _))
  rw [d,zero_eval,add_zero] at g
  obtain ⟨c,h,l,o⟩ := m
  have ne : c ≠ 0 := by
    intro u
    rcases k with u₁|⟨i,q,u₁⟩
    · exact u₁ (by rw [h,u,zero_mul])
    have t : i ∉ s := fun v => u₁ (z _ v)
    exact u₁ (by rw [o _ (mem_sdiff.mpr ⟨r q,t⟩),u,zero_mul])
  refine ⟨?_,d⟩
  apply (mul_eq_zero.mp (show c * a.eval p = 0 from ?_)).resolve_left ne
  rw [Col.eval, h,l,support_dot (y.mono n) (w := c • p.r) o,dotProduct_smul,smul_eq_mul] at g
  unfold eval
  linear_combination g

theorem Clan.internal (o : Ordered M) (c : Clan M A L s p) (r : A ⊆ L)
    (n : w ⊆ L \ s) (m : Ratio (L \ s) p x) (k : Ordinary A x)
    (g : Climb M s x t) : Interior M w t p x := by
  induction g with
  | stop z => exact Interior.start r n m k z
  | step h g ih =>
    exact (Interior.peel o ((g.track o).top (o.low _)) (m.sub n)).mpr
      ⟨h.2.1,ih (c.ratio _ h.1) (c.ord _ h.1)⟩

theorem Clan.reduce (o : Ordered M) (c : Clan M A L s p)
    (m : Ratio (L \ s) p x) (n : w ⊆ L) (a : Two M w x y) :
    Two M (w \ s) p y ∧ Track M s x (w ∩ s) := by
  have h : w \ s ⊆ L \ s := sdiff_subset_sdiff n Subset.rfl
  have f (i) (v : i ∈ s) := (c.ratio i v).sub h
  have r : Disjoint (w \ s) (w ∩ s) := disjoint_left.mpr
    fun _ y z => (mem_sdiff.mp y).2 (mem_inter.mp z).2
  obtain ⟨q,g⟩ := (separate o r (fun _ k => f _ (mem_inter.mp k).2) (m.sub h)).mp
    (by rwa [sdiff_union_inter])
  exact ⟨q,g.track o inter_subset_right (m.sub h) f⟩

theorem Clan.avoid (o : Ordered M) (c : Clan M A L s p)
    (n : w ⊆ L) (a : Two M w p y) : Disjoint w s := by
  have z := (c.reduce o (.refl _ _) n a).2
  by_contra d
  have b : (w ∩ s).Nonempty := not_disjoint_iff_nonempty_inter.mp d
  have l {q} (e : Track M s p q) (u : q.Nonempty) : False := by
    cases e with
    | stop => simp at u
    | step k j _ _ => exact j (c.off _ k)
  exact l z b

theorem Clan.impossible (o : Ordered M) (c : Clan M A L s p)
    (m : Ratio (L \ s) p x) (l : Ratio (L \ s) p y) (n : w ⊆ L)
    (a : Two M w x y) : False := by
  obtain ⟨u,k,_,f,g⟩ := (c.reduce o m n a).1.solve o 0 0 1
  exact zero_ne_one ((l.kill (k.mono (sdiff_subset_sdiff n Subset.rfl)) f).symm.trans g)

end FastLDMI.Arms.Dag
