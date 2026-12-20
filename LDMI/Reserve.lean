import LDMI.Site

/-! Linear storage for live labels. Count new flowers and pending old
flowers separately. This allows equality of real supports across those
two families during an internal search. -/

open Finset
namespace LDMI
variable {V K W : Type*} [DecidableEq V] {f : Frame V} {d : Dual V W}
  {J L S : Finset V} {b h k i : V}

theorem Rich.gap (p : Rich f d h) (l : Lam f d) (hh : h ∈ d.cuts)
    (hk : k ∈ d.cuts) (m : k ∈ d.inside h) : d.reals f k ⊂ d.reals f h := by
  constructor
  · intro i hi
    obtain ⟨u,v⟩ := Dual.mem_reals.mp hi
    exact Dual.mem_reals.mpr ⟨u,l.trans hh hk m v⟩
  · obtain ⟨i,hi,ne⟩ := p k (Dual.mem_below.mpr ⟨hk,m⟩)
    exact fun e => ne (Dual.mem_reals.mp (e hi)).2

theorem Lam.rigid_labels (l : Lam f d) (sub : J ⊆ d.cuts) (rich : ∀ h ∈ J, Rich f d h) :
    Set.InjOn (d.reals f) J := by
  intro h hh k hk eq
  have u := sub hh
  have v := sub hk
  by_contra n
  rcases l.nest h u k v n with e|e|e
  · exact (rich k hk).gap l v u (e (d.center h)) |>.ne eq
  · exact (rich h hh).gap l u v (e (d.center k)) |>.ne eq.symm
  · obtain ⟨i,hi⟩ := l.hit _ u
    have a := d.under h (Dual.mem_reals.mp hi).2
    rw [eq] at hi
    exact disjoint_left.mp e a (d.under k (Dual.mem_reals.mp hi).2)

theorem Lam.count_nz (l : Lam f d) (sub : J ⊆ d.cuts) (rich : ∀ h ∈ J, Rich f d h)
    (cover : ∀ h ∈ J, d.reals f h ⊆ L) (ne : L.Nonempty) :
    J.card + 1 ≤ 2 * L.card := by
  induction L using Finset.strongInductionOn generalizing J with
  | _ L ih =>
    let P := J.filter fun k => d.reals f k ≠ L
    have p : P ⊆ J := filter_subset ..
    have full : (J \ P).card ≤ 1 := by
      apply card_le_one.mpr
      intro i hi j hj
      have a : d.reals f i = L := by unfold P at hi; grind
      have b : d.reals f j = L := by unfold P at hj; grind
      exact l.rigid_labels sub rich (mem_sdiff.mp hi).1 (mem_sdiff.mp hj).1 (a.trans b.symm)
    rw [card_sdiff_of_subset p] at full
    by_cases e : P.Nonempty
    · obtain ⟨k,hk,maxi⟩ := exists_max_image P (fun k => (d.inside k).card) e
      let R := d.reals f k
      let T := P.filter fun h => h ∈ d.bag k
      have tr : T ⊆ P := filter_subset ..
      have kr := sub (p hk)
      have sr : R ⊂ L := Finset.ssubset_iff_subset_ne.mpr ⟨cover k (p hk),(mem_filter.mp hk).2⟩
      have hit := l.hit k kr
      have s1 : T ⊆ J := tr.trans p
      have s2 : P \ T ⊆ J := sdiff_subset.trans p
      have c1 : ∀ h ∈ T, d.reals f h ⊆ R := by
        intro h ht
        rcases Dual.mem_bag.mp (mem_filter.mp ht).2 with eq|u
        · subst h; exact Subset.refl _
        exact ((rich k (p hk)).gap l kr (sub (s1 ht)) u).1
      have c2 : ∀ h ∈ P \ T, d.reals f h ⊆ L \ R := by
        intro h ht
        have m := (mem_sdiff.mp ht).1
        have n : h ∉ d.bag k := fun e => (mem_sdiff.mp ht).2 (mem_filter.mpr ⟨m,e⟩)
        have vh := sub (s2 ht)
        have z : k ∉ d.inside h := fun u => (l.smaller vh kr u).not_ge (maxi h m)
        have ds := l.disjoint kr vh (not_or.mp (Dual.mem_bag.not.mp n)).1
          (not_or.mp (Dual.mem_bag.not.mp n)).2 z
        intro i hi
        exact mem_sdiff.mpr ⟨cover _ (s2 ht) hi,fun e =>
          disjoint_left.mp ds (d.under k (Dual.mem_reals.mp e).2)
            (d.under h (Dual.mem_reals.mp hi).2)⟩
      have u := ih R sr (s1.trans sub) (fun _ h => rich _ (s1 h)) c1 hit
      have nR : R.Nonempty := hit
      have hc := card_pos.mpr nR
      have lt := card_lt_card sr
      have diff := card_sdiff_of_subset sr.1
      have ss : L \ R ⊂ L := Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset,
        fun e => by have := congrArg Finset.card e; omega⟩
      have v := ih (L \ R) ss (s2.trans sub) (fun _ h => rich _ (s2 h)) c2
        (card_pos.mp (by omega))
      rw [card_sdiff_of_subset tr] at v
      have := card_le_card tr
      omega
    · have := card_pos.mpr ne
      rw [not_nonempty_iff_eq_empty.mp e,card_empty] at full
      omega

theorem Lam.count (l : Lam f d) (sub : J ⊆ d.cuts) (rich : ∀ h ∈ J, Rich f d h)
    (cover : ∀ h ∈ J, d.reals f h ⊆ L) : J.card ≤ 2 * L.card := by
  by_cases e : J.Nonempty
  · obtain ⟨h,hh⟩ := e
    exact (Nat.le_succ _).trans (l.count_nz sub rich cover ((l.hit _ (sub hh)).mono (cover h hh)))
  simp [not_nonempty_iff_eq_empty.mp e]

/-- Capacity depends on the number of actual vertices only. -/
def Roomy (f : Frame V) := 6 * f.real.card < f.bank.card

variable [Fintype V] [Field K] [Field W] [LinearOrder W] [IsStrictOrderedRing W]
  {I : Problem V K W} {r : State V K W} {z : Site V} {u : V → Menu V}
set_option linter.unusedSectionVars false

def Space (I : Problem V K W) (r : State V K W) (z : Site V) :=
  (r.d.cuts \ z.labels r).card + 2 * (z.real r I.f).card < I.f.bank.card

theorem Roomy.all (p : Roomy I.f) (r : State V K W) : Space I r .all := by
  unfold Roomy at p
  simp [Space,Site.labels,Site.real]; omega

theorem Equipped.size (eq : Equipped I.f r u J)
    (l : Lam I.f r.d) (sub : J ⊆ r.d.cuts) : J.card ≤ 2 * I.f.real.card :=
  l.count sub (fun h hh => (eq h hh).rich) (fun _ _ => inter_subset_left)

theorem Focus.count (a : Focus I r z) (e : Equipped I.f r u (z.labels r)) :
    (z.labels r).card ≤ 2 * (z.real r I.f).card :=
  a.lam.count (z.label_sub r) (fun h hh => (e h hh).rich) (fun _ h => a.local_real h)

theorem Focus.reserve (a : Focus I r z) (e : Equipped I.f r u (z.labels r)) (sp : Space I r z) :
    (I.f.bank \ r.d.cuts).Nonempty := by
  unfold Space at sp
  rw [card_sdiff_of_subset (z.label_sub r)] at sp
  rw [← card_pos,card_sdiff_of_subset a.lam.bank]
  have := a.count e
  omega

end LDMI
