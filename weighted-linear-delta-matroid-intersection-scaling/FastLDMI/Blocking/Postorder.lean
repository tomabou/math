import FastLDMI.Blocking.Measure

/-!
A list of shells sorted by their stored cardinalities suffices.
We bound both its length and the sum of lengths of its members.
All computations of cut times use one representative and one count,
rather than performing a subset comparison per pair of cuts.
-/
namespace FastLDMI.Blocking.Regions
open LDMI HI Finset Frozen
noncomputable section

variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
  {F : Frozen T I R K} {d : ℕ} {t : Finset T} {s : Finset I}
  {P : Finset (Finset (V T I R))} {C D H : Finset (V T I R)}
  {x y i j : V T I R} {a : R} {b : I}


def queue (F : Frozen T I R K) :=
  (F.cuts.map Prod.fst).insertionSort (fun C D => C.card ≤ D.card)

variable [Field K] [Fintype T] [Fintype I] [Fintype R] {M : Mat (Axes T I) K}


structure Pending (M : Mat (Axes T I) K) (F : Frozen T I R K) (d : ℕ)
    (P : Finset (Finset (V T I R))) (L : List (Finset (V T I R))) : Prop
    extends Frontier M F d P where
  exact : ∀ C, C ∈ L ↔ ExistsCut F C ∧ C ∉ P
  distinct : L.Nodup
  sorted : L.Pairwise (fun C D => C.card ≤ D.card)

variable {L : List (Finset (V T I R))}

omit [DecidableEq T] [DecidableEq I] [DecidableEq R] [Field K] [Fintype T] [Fintype I] [Fintype R] in
theorem queue_size (F : Frozen T I R K) : (queue F).length = F.cuts.length := by
  simp [queue]

theorem Pending.all (v : F.Valid M d) (g : F.Grades d) :
    Pending M F d ∅ (queue F) := by
  let r := fun C D : Finset (V T I R) => C.card ≤ D.card
  have : Std.Total r := ⟨fun _ _ => le_total _ _⟩
  have : IsTrans _ r := ⟨fun _ _ _ => le_trans⟩
  refine ⟨⟨v,g,by simp,by simp⟩,?_,?_,List.pairwise_insertionSort r _⟩
  · intro C
    simp [queue,ExistsCut]
  exact (List.perm_insertionSort r _).nodup_iff.mpr v.distinct

theorem Pending.next (q : Pending M F d P (H::L)) :
    ExistsCut F H ∧ Focus M F d P H ∧ Pending M F d (insert H P) L := by
  obtain ⟨h,n⟩ := (q.exact H).mp List.mem_cons_self
  obtain ⟨m,e⟩ := List.pairwise_cons.mp q.sorted
  obtain ⟨u,v⟩ := List.nodup_cons.mp q.distinct
  have f : Focus M F d P H := by
    refine ⟨q.toFrontier,.inl h,n,?_⟩
    intro C c z
    by_contra a
    have b := (q.exact C).mpr ⟨c,a⟩
    exact (card_lt_card z).not_ge (m C ((List.mem_cons.mp b).resolve_left (Finset.ssubset_iff_subset_ne.mp z).2))
  refine ⟨h,f,f.advance h,?_,v,e⟩
  intro C
  constructor
  · intro a
    obtain ⟨j,k⟩ := (q.exact C).mp (List.mem_cons_of_mem H a)
    exact ⟨j,fun r => (mem_insert.mp r).elim (fun eq => u (eq ▸ a)) k⟩
  rintro ⟨j,k⟩
  have a := (q.exact C).mpr ⟨j,fun u => k (mem_insert_of_mem u)⟩
  exact (List.mem_cons.mp a).resolve_left (fun b => k (mem_insert.mpr (.inl b)))

theorem Pending.top (q : Pending M F d P []) : Focus M F d P univ := by
  refine ⟨q.toFrontier,.inr rfl,fun m => (q.done _ m).ne q.valid rfl,?_⟩
  intro C c _
  by_contra a
  exact List.not_mem_nil ((q.exact _).mpr ⟨c,a⟩)

theorem Pending.length (q : Pending M F d P L) :
    L.length ≤ (live F P univ univ).card := by
  induction L generalizing P with
  | nil => simp
  | cons H L ih =>
    obtain ⟨h,f,p⟩ := q.next
    obtain ⟨a,_,w⟩ := h.branch q.valid.dual.proper
    exact (ih p).trans_lt (f.drop h w)

theorem Pending.limit (q : Pending M F d P L) :
    L.length ≤ Fintype.card (V T I R) := q.length.trans (card_le_univ _)

theorem cut_limit (v : F.Valid M d) (g : F.Grades d) :
    F.cuts.length ≤ Fintype.card (V T I R) := by
  rw [← queue_size]
  exact (Pending.all v g).limit

theorem ExistsCut.depth (h : ExistsCut F H) (v : F.Valid M d) :
    0 < F.atCut d H ∧ F.atCut d H < d := by
  have z := cut_order v h (ssubset_univ_iff.mpr (h.ne v))
  rw [root_time v] at z
  obtain ⟨a,_,w⟩ := h.branch v.dual.proper
  obtain ⟨e,m,rfl⟩ := h
  obtain ⟨b,c⟩ := v.on_shell m w
  exact ⟨b.trans_lt c,z⟩

theorem Pending.single (q : Pending M F d P L) (x : V T I R) :
    (L.toFinset.filter (fun C => x ∈ C)).card ≤ d := by
  let k := fun C => (F.atCut d C).toNat
  have uniq {C D} (u : C ∈ L) (w : D ∈ L) (e : C ⊂ D) : k C < k D := by
    have z := (q.exact C).mp u
    have a := cut_order q.valid z.1 e
    have b := z.1.depth q.valid
    unfold k; omega
  have inj : Set.InjOn k (L.toFinset.filter fun C => x ∈ C) := by
    intro C m D n eq
    rw [mem_coe] at m n
    obtain ⟨a,b⟩ := mem_filter.mp m
    obtain ⟨c,h⟩ := mem_filter.mp n
    rw [List.mem_toFinset] at a c
    have u := ((q.exact _).mp a).1
    have w := ((q.exact _).mp c).1
    rcases Node.lam (.inl u) q.valid (.inl w) with s|s|s
    · by_contra e
      exact (uniq a c (Finset.ssubset_iff_subset_ne.mpr ⟨s,e⟩)).ne eq
    · by_contra e
      exact (uniq c a (Finset.ssubset_iff_subset_ne.mpr ⟨s,Ne.symm e⟩)).ne eq.symm
    exact False.elim (disjoint_left.mp s b h)
  rw [← card_image_of_injOn inj,← card_range d]
  apply card_le_card
  intro i m
  obtain ⟨C,a,rfl⟩ := mem_image.mp m
  have b := ((q.exact C).mp (List.mem_toFinset.mp (mem_filter.mp a).1)).1.depth q.valid
  rw [mem_range]; unfold k; omega

theorem Pending.depth_sum (q : Pending M F d P L) :
    (L.map card).sum ≤ Fintype.card (V T I R)*d := by
  rw [← List.sum_toFinset card q.distinct]
  calc
    _ = ∑ C ∈ L.toFinset, ∑ x : V T I R, if x ∈ C then 1 else 0 := by
      apply sum_congr rfl
      intro C _
      rw [← card_filter]
      simp
    _ = ∑ x : V T I R, (L.toFinset.filter fun C => x ∈ C).card := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => (card_filter _ _).symm
    _ ≤ ∑ _x : V T I R, d := sum_le_sum fun x _ => q.single x
    _ = _ := by simp

theorem Focus.price (f : Focus M F d P H) (u : x ∈ H) :
    F.atCut d H = (d:ℤ) - (F.cuts.map fun e =>
      if x ∈ e.1 ∧ H.card ≤ e.1.card then (e.2:ℤ) else 0).sum := by
  unfold atCut
  congr 2
  apply List.map_congr_left
  intro e m
  have eq : H ⊆ e.1 ↔ x ∈ e.1 ∧ H.card ≤ e.1.card := by
    refine ⟨fun z => ⟨z u,card_le_card z⟩,?_⟩
    rintro ⟨a,b⟩
    rcases f.node.lam f.valid (.inl ⟨_,m,rfl⟩) with k|k|k
    · exact k
    · exact (eq_of_subset_of_card_le k b).symm.le
    exact False.elim (disjoint_left.mp k u a)
  simp only [eq]

end
end FastLDMI.Blocking.Regions
