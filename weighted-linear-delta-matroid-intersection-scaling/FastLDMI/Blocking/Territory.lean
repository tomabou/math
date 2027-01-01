import FastLDMI.Blocking.Pockets

/-!
A block is named by a surviving right coordinate. Its crew is the
disjoint set of original real pairs it can supply. An inherited tip
which has no child is allowed. Its crew is empty.
-/

namespace FastLDMI.Blocking.Regions
open LDMI HI Finset Frozen
noncomputable section

variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
  {F : Frozen T I R K} {d : ℕ} {t : Finset T} {s : Finset I}
  {P : Finset (Finset (V T I R))} {C D H : Finset (V T I R)}
  {x y i j : V T I R} {a : R} {b : I}


def leftOf : V T I R → V T I R
  | .inr (.inr p) => .inr (.inl p)
  | x => x

def Right (x : V T I R) := ∃ p : I ⊕ R, x = .inr (.inr p)
def Aux (x : V T I R) := ∃ a, x = tip a

def crew (P : Finset (Finset (V T I R))) (x : V T I R) :=
  (pocket P x).toRight.toRight.toLeft

def weight (P : Finset (Finset (V T I R))) (s : Finset I) (x : V T I R) :=
  (s ∩ crew P x).card

theorem crew_mem : b ∈ crew P x ↔ snd b ∈ pocket P x := by simp [crew,snd]

omit [DecidableEq T] [DecidableEq I] [DecidableEq R] in
theorem Right.elim (u : Right x) : (∃ i, x = snd i) ∨ ∃ j, x = tip j := by
  obtain ⟨i|j,rfl⟩ := u
  · exact .inl ⟨i,rfl⟩
  exact .inr ⟨j,rfl⟩

omit [DecidableEq T] [DecidableEq I] [DecidableEq R] in
theorem Right.inj (u : Right x) (v : Right y) (e : leftOf x = leftOf y) : x = y := by
  obtain ⟨i,rfl⟩ := u
  obtain ⟨j,rfl⟩ := v
  simpa [leftOf] using e

omit [DecidableEq T] [DecidableEq I] [DecidableEq R] in
theorem Right.apart (u : Right x) (v : Right y) : leftOf x ≠ y := by
  obtain ⟨i,rfl⟩ := u
  obtain ⟨j,rfl⟩ := v
  simp [leftOf]

theorem crew_real (h : Awake P (snd b)) : crew P (snd b) = {b} := by
  change ClearAt P (snd b) at h
  ext i
  rw [crew_mem,h.pocket_eq]
  simp [snd]

theorem crew_tip (h : ClearAt P (tip a)) : crew P (tip a) = ∅ := by
  ext i
  rw [crew_mem,h.pocket_eq]
  simp [snd,tip]

theorem weight_real (h : Awake P (snd b)) :
    weight P s (snd b) = if b ∈ s then 1 else 0 := by
  rw [weight,crew_real h]
  by_cases m : b ∈ s <;> simp [m]

theorem weight_zero : weight P s x = 0 ↔ s ∩ crew P x = ∅ := card_eq_zero

theorem crew_component (x : V T I R) (P : Finset (Finset (V T I R)))
    (s : Finset I) : s ∩ crew P x ⊆ s := inter_subset_left

variable [Fintype T] [Fintype I] [Fintype R]

def present (F : Frozen T I R K) (P : Finset (Finset (V T I R))) (H : Finset (V T I R))
    (s : Finset I) := by
  classical
  exact H.filter fun x => Right x ∧ x ∈ live F P ∅ s

def blocks (F : Frozen T I R K) (P : Finset (Finset (V T I R))) (H : Finset (V T I R)) :=
  present F P H univ

def starts (H : Finset (V T I R)) (t : Finset T) :=
  H ∩ t.image root

def floorSet (F : Frozen T I R K) (P : Finset (Finset (V T I R))) (H : Finset (V T I R))
    (t : Finset T) (s : Finset I) := live F P t s ∩ H

omit [Fintype T] [Fintype I] [Fintype R] in
@[simp] theorem present_mem :
    x ∈ present F P H s ↔ x ∈ H ∧ Right x ∧ x ∈ slots ∅ s F.used ∧ Awake P x := by
  classical
  simp only [present,mem_filter,live_mem]

omit [Fintype T] [Fintype R] in
theorem blocks_mem : x ∈ blocks F P H ↔
    x ∈ H ∧ Right x ∧ x ∈ slots ∅ univ F.used ∧ Awake P x := present_mem

omit [Fintype T] [Fintype I] [Fintype R] in
@[simp] theorem floor_mem :
    x ∈ floorSet F P H t s ↔ x ∈ slots t s F.used ∧ Awake P x ∧ x ∈ H := by
  simp only [floorSet,mem_inter,live_mem,and_assoc]

omit [Fintype T] [Fintype R] in
theorem blocks_real : snd b ∈ blocks F P H ↔ snd b ∈ H ∧ Awake P (snd b) := by
  rw [blocks_mem]
  simp [show Right (snd (T:=T) (R:=R) b) from ⟨_,rfl⟩]

omit [Fintype T] [Fintype R] in
theorem blocks_tip : tip a ∈ blocks F P H ↔
    tip a ∈ H ∧ a ∈ F.used ∧ Awake P (tip a) := by
  rw [blocks_mem]
  simp [show Right (tip (T:=T) (I:=I) a) from ⟨_,rfl⟩]

omit [Fintype T] [Fintype R] in
theorem present_sub (F : Frozen T I R K) (P : Finset (Finset (V T I R)))
    (H : Finset (V T I R)) (s : Finset I) : present F P H s ⊆ blocks F P H := by
  intro x hx
  obtain ⟨h,m,w,n⟩ := present_mem.mp hx
  exact blocks_mem.mpr ⟨h,m,slots_mono Subset.rfl (subset_univ _) Subset.rfl w,n⟩

omit [Fintype T] [Fintype R] in
theorem present_iff : x ∈ present F P H s ↔
    x ∈ blocks F P H ∧ (0 < weight P s x ∨ Aux x) := by
  by_cases m : x ∈ blocks F P H
  · obtain ⟨_,r,_,a⟩ := blocks_mem.mp m
    rw [and_iff_right m]
    rcases r.elim with ⟨i,rfl⟩|⟨j,rfl⟩
    · rw [weight_real a,present_mem]
      obtain ⟨h,r,_,_⟩ := blocks_mem.mp m
      simp [Aux,snd,tip,slots] at *
      split <;> simp_all
    obtain ⟨h,r,u,w⟩ := blocks_mem.mp m
    simp only [present_mem,h,r,w,mem_tip,true_and,and_true] at u ⊢
    exact iff_of_true u (.inr ⟨j,rfl⟩)
  exact iff_of_false (fun h => m (present_sub _ _ _ _ h)) (fun h => m h.1)

omit [Fintype T] [Fintype I] [Fintype R] in
theorem floor_present (h : x ∈ present F P H s) : x ∈ floorSet F P H t s := by
  obtain ⟨u,r,c,w⟩ := present_mem.mp h
  exact floor_mem.mpr ⟨slots_mono (empty_subset _) Subset.rfl Subset.rfl c,w,u⟩

variable [Field K] {M : Mat (Axes T I) K}

theorem Frontier.crew_disjoint (q : Frontier M F d P) (e : Awake P x) (r : Awake P y)
    (ne : x ≠ y) : Disjoint (crew P x) (crew P y) := by
  rw [disjoint_left]
  exact fun _ a b => ne (q.unique e r (crew_mem.mp a) (crew_mem.mp b))

theorem Focus.crew_sub (f : Focus M F d P H) (e : x ∈ H) : crew P x ⊆ realSet H :=
  fun _ m => real_mem.mpr ((f.node.real f.valid _).mpr (f.inside e (crew_mem.mp m)))

theorem Frontier.budtip (q : Frontier M F d P) {z : R} (u : tip z ∈ H)
    (w : z ∈ F.used) (n : Awake P (tip z)) (r : ¬ClearAt P (tip z)) :
    tip z ∈ blocks F P H ∧ (crew P (tip z)).Nonempty := by
  obtain ⟨e,m,p⟩ := (q.exposed n r).1
  obtain ⟨i,h⟩ := q.valid.inhabited _ m
  rw [p] at h
  exact ⟨blocks_tip.mpr ⟨u,w,n⟩,i,crew_mem.mpr
    ((q.proper (q.maximal r)).real i |>.mp (real_mem.mp h))⟩

theorem Frontier.clear_used (q : Frontier M F d P) (e : ¬ClearAt P x) (w : Awake P x) :
    ∃ a ∈ F.used, x = tip a := by
  have m := q.maximal e
  obtain ⟨i,h,j⟩ := (q.done _ m).branch q.valid.dual.proper
  exact ⟨i,h,(split_eq (q.proper m) j _ (pocket_self _ _)).mp (w _ m)⟩

theorem Focus.owner (f : Focus M F d P H) (m : b ∈ realSet H) :
    ∃ x ∈ blocks F P H, b ∈ crew P x := by
  have u := (f.node.real f.valid b).mp (real_mem.mp m)
  obtain ⟨x,w,r⟩ := f.locate (snd b)
  have k := (f.pocket_side f.node f.fresh r).mp u
  refine ⟨x,?_,crew_mem.mpr r⟩
  by_cases o : ClearAt P x
  · rw [o.pocket_eq,mem_singleton] at r
    subst x
    exact blocks_real.mpr ⟨u,w⟩
  obtain ⟨a,m,rfl⟩ := f.clear_used o w
  exact blocks_tip.mpr ⟨k,m,w⟩

theorem Focus.covered (f : Focus M F d P H) :
    (blocks F P H).biUnion (crew P) = realSet H := by
  ext i
  exact mem_biUnion.trans ⟨by rintro ⟨x,h,a⟩; exact f.crew_sub (blocks_mem.mp h).1 a,
    fun h => f.owner h⟩

theorem Focus.covering (f : Focus M F d P H) (s : Finset I) :
    (blocks F P H).biUnion (fun x => s ∩ crew P x) = s ∩ realSet H := by
  ext i
  rw [← f.covered]
  simp only [mem_biUnion,mem_inter]
  grind

theorem Focus.count (f : Focus M F d P H) (s : Finset I) :
    ∑ x ∈ blocks F P H, weight P s x = (s ∩ realSet H).card := by
  rw [← f.covering,card_biUnion]
  · rfl
  intro x m y n ne
  exact (f.crew_disjoint (blocks_mem.mp m).2.2.2 (blocks_mem.mp n).2.2.2 ne).mono
    inter_subset_right inter_subset_right

theorem Focus.pairs (f : Focus M F d P H) (s : Finset I) :
    ∑ x ∈ present F P H s, weight P s x = (s ∩ realSet H).card := by
  rw [← f.count]
  refine sum_subset (present_sub _ _ _ _) ?_
  exact fun x m n => Nat.eq_zero_of_not_pos (fun u => n (present_iff.mpr ⟨m,.inl u⟩))

end
end FastLDMI.Blocking.Regions
