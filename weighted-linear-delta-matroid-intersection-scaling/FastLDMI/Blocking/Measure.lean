import FastLDMI.Blocking.Territory

/-!
Accounting for sparse construction. A pair of physical coordinates
is charged only when they first become part of one processed shell.
Using all physical coordinates as the measure of a pocket also covers
the cost of stored auxiliary directions.
-/
namespace FastLDMI.Blocking.Regions
open LDMI HI Finset Frozen
noncomputable section

variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
  {F : Frozen T I R K} {d : ℕ} {t : Finset T} {s : Finset I}
  {P : Finset (Finset (V T I R))} {C D H : Finset (V T I R)}
  {x y i j : V T I R} {a : R} {b : I}


def covered (P : Finset (Finset (V T I R))) :=
  P.biUnion (fun C => C ×ˢ C)

def increase (P : Finset (Finset (V T I R))) (H : Finset (V T I R)) :=
  (H ×ˢ H) \ covered P

theorem covered_step (P : Finset (Finset (V T I R))) (H : Finset (V T I R)) :
    (covered (insert H P)).card = (covered P).card + (increase P H).card := by
  have z : covered (insert H P) = covered P ∪ increase P H := by
    ext y
    simp only [covered,increase,mem_union,mem_sdiff,mem_biUnion,exists_mem_insert]
    grind
  rw [z,card_union_of_disjoint]
  exact disjoint_left.mpr (fun _ a b => (mem_sdiff.mp b).2 a)

theorem increase_mem : (i,j) ∈ increase P H ↔
    i ∈ H ∧ j ∈ H ∧ ∀ C ∈ P, ¬ (i ∈ C ∧ j ∈ C) := by
  simp [increase,covered,and_assoc]

theorem pocket_pos (P : Finset (Finset (V T I R))) (x : V T I R) :
    0 < (pocket P x).card := card_pos.mpr ⟨x,pocket_self _ _⟩

theorem crew_le (P : Finset (Finset (V T I R))) (x : V T I R) :
    (crew P x).card ≤ (pocket P x).card := by
  refine card_le_card_of_injOn (snd (T:=T) (R:=R)) ?_ ?_
  · exact fun _ h => crew_mem.mp h
  intro i _ j _
  simp [snd]

variable [Field K] [Fintype T] [Fintype I] [Fintype R] {M : Mat (Axes T I) K}


theorem increase_top (P : Finset (Finset (V T I R))) (H : Finset (V T I R)) :
    (increase P H).card ≤ (Fintype.card (V T I R))^2 := by
  simpa [Fintype.card_prod,pow_two] using card_le_univ (increase P H)

theorem Frontier.separated (q : Frontier M F d P) (m : Awake P x) (n : Awake P y)
    (e : x ≠ y) : Disjoint (pocket P x) (pocket P y) :=
  disjoint_left.mpr (fun _ a b => e (q.unique m n a b))

theorem Focus.disjoint (f : Focus M F d P H) :
    (blocks F P H : Set _).PairwiseDisjoint (pocket P) := by
  intro i hi j hj
  exact f.separated (blocks_mem.mp hi).2.2.2 (blocks_mem.mp hj).2.2.2

theorem Focus.sizes (f : Focus M F d P H) :
    ∑ x ∈ blocks F P H, (pocket P x).card ≤ H.card := by
  rw [← card_biUnion f.disjoint]
  exact card_le_card (biUnion_subset.mpr (fun _ m => f.inside (blocks_mem.mp m).1))

theorem Focus.others (f : Focus M F d P H) (m : x ∈ blocks F P H) :
    ∑ y ∈ (blocks F P H).erase x, (pocket P y).card ≤ (H \ pocket P x).card := by
  rw [card_sdiff_of_subset (f.inside (blocks_mem.mp m).1)]
  have z := f.sizes
  rw [← add_sum_erase _ _ m] at z
  omega

theorem Focus.leaves (f : Focus M F d P H) (m : x ∈ blocks F P H) :
    (pocket P x ×ˢ (H \ pocket P x)) ⊆ increase P H := by
  rintro ⟨i,j⟩ w
  obtain ⟨a,b⟩ := mem_product.mp w
  obtain ⟨k,n⟩ := mem_sdiff.mp b
  exact increase_mem.mpr ⟨f.inside (blocks_mem.mp m).1 a,k,fun _ h t =>
    n (f.cover h t.1 a t.2)⟩

theorem Focus.cross (f : Focus M F d P H) :
    ∑ x ∈ blocks F P H, (pocket P x).card * (H \ pocket P x).card ≤ (increase P H).card := by
  let A := fun x => pocket P x ×ˢ (H \ pocket P x)
  have d : (blocks F P H : Set _).PairwiseDisjoint A := by
    intro i hi j hj n
    exact disjoint_left.mpr fun _ a b =>
      disjoint_left.mp (f.disjoint hi hj n) (mem_product.mp a).1 (mem_product.mp b).1
  have z : (blocks F P H).biUnion A ⊆ increase P H :=
    biUnion_subset.mpr (fun _ m => f.leaves m)
  have e := card_le_card z
  rw [card_biUnion d] at e
  simpa only [A,card_product] using e

theorem Focus.span (f : Focus M F d P H) :
    (blocks F P H).card * H.card ≤ H.card + (increase P H).card := by
  refine le_trans ?_ (Nat.add_le_add f.sizes f.cross)
  rw [← sum_add_distrib]
  have z : (blocks F P H).card * H.card = ∑ _x ∈ blocks F P H, H.card := by simp
  rw [z]
  apply sum_le_sum
  intro x m
  have eq := card_sdiff_add_card_eq_card (f.inside (blocks_mem.mp m).1)
  have q := Nat.le_mul_of_pos_left (H \ pocket P x).card (pocket_pos P x)
  omega

theorem Focus.stages (_f : Focus M F d P H) :
    (blocks F P H).card ≤ H.card := card_le_card fun _ m => (blocks_mem.mp m).1

theorem Focus.drop (f : Focus M F d P H) (h : ExistsCut F H) (u : splits H a) :
    (live F (insert H P) univ univ).card < (live F P univ univ).card := by
  apply card_lt_card
  constructor
  · intro x m
    obtain ⟨k,w⟩ := live_mem.mp m
    exact live_mem.mpr ⟨k,(awake_insert.mp w).2⟩
  intro t
  have sub : realSet H ⊆ crew P (tip a) := by
    intro i m
    obtain ⟨x,p,q⟩ := f.owner m
    obtain ⟨l,r,z,b⟩ := blocks_mem.mp p
    have k := t (live_mem.mpr ⟨slots_mono (empty_subset _) Subset.rfl Subset.rfl z,b⟩)
    have g := (awake_insert.mp (live_mem.mp k).2).1
    have e := (split_eq (h.proper f.valid) u _ l).mp g
    exact e ▸ q
  obtain ⟨e,m,rfl⟩ := h
  by_cases z : ClearAt P (tip a)
  · obtain ⟨i,k⟩ := f.valid.inhabited _ m
    rw [crew_tip z] at sub
    exact notMem_empty _ (sub k)
  obtain ⟨b,n,k⟩ := f.done _ (f.maximal z)
  have r : b.1 ⊂ e.1 := by rw [k]; exact f.lower u.1 z
  apply (f.valid.growth _ n _ m r).2
  intro i hi
  rw [real_mem,k,(f.proper (f.maximal z)).real]
  exact crew_mem.mp (sub hi)

end
end FastLDMI.Blocking.Regions
