import FastLDMI.Blocking.Profile

/-!
Before computing a shell one may peel the two positions of every
empty non-inherited child. The test coordinate is projected, while
all internal contacts still use the original two positions.
-/

namespace FastLDMI.Blocking.Regions
open LDMI HI Finset Frozen
noncomputable section

variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
  {F : Frozen T I R K} {d : ℕ} {t : Finset T} {s : Finset I}
  {P : Finset (Finset (V T I R))} {C D H : Finset (V T I R)}
  {x y i j : V T I R} {a : R} {b : I}

variable [Field K] [Fintype T] [Fintype I] [Fintype R] {M : Mat (Axes T I) K}
variable {u : Family T I R K}


def burning (F : Frozen T I R K) (P : Finset (Finset (V T I R))) (H : Finset (V T I R))
    (s : Finset I) := (engaged F P H s).filter (fun x => 0 < weight P s x)

def ground (F : Frozen T I R K) (P : Finset (Finset (V T I R))) (H : Finset (V T I R))
    (t : Finset T) (s : Finset I) := arena H t (burning F P H s)

omit [Fintype T] [Fintype R] [Field K] in
@[simp] theorem burning_mem : x ∈ burning F P H s ↔
    x ∈ blocks F P H ∧ leftOf x ∈ H ∧ 0 < weight P s x := by
  simp only [burning,mem_filter,engaged_mem,present_iff]
  tauto

omit [Fintype T] [Fintype I] [Fintype R] [Field K] in
theorem burning_sub : burning F P H s ⊆ engaged F P H s := filter_subset _ _

theorem Focus.ground_sub (f : Focus M F d P H) :
    ground F P H t s ⊆ floorSet F P H t s := by
  rw [f.floor]
  exact arena_mono burning_sub

theorem Focus.sleep (_f : Focus M F d P H) (m : x ∈ engaged F P H s)
    (v : weight P s x = 0) : Aux x := by
  have r := (present_iff.mp (engaged_mem.mp m).1).2
  exact r.resolve_left (fun a => a.ne' v)

theorem Rows.sleep_edge (r : Rows M F d P u) (f : Focus M F d P H)
    (m : x ∈ engaged F P H s) (v : weight P s x = 0) :
    Edge (pull (tightTable F d) (u s)) x (leftOf x) := by
  obtain ⟨j,rfl⟩ := f.sleep m v
  obtain ⟨l,_,b,c⟩ := present_mem.mp (engaged_mem.mp m).1
  have z : Edge (tightTable F d) (bud j) (tip j) :=
    tight_edge.mpr ⟨r.valid.pivotable _ (mem_tip.mp b),r.valid.aux_level (mem_tip.mp b)⟩
  obtain ⟨w,a,k⟩ := r.vacant c s v
  have g : u s (bud j) = basis (bud j) := r.plain (x := bud j) c (by simp [Aux]) _
  change contact _ (u s (tip j)) (u s (bud j)) ≠ 0
  rw [show u s (tip j) = (fun i => w * basis (tip j) i) from funext k,g,contact_scalar]
  apply mul_ne_zero a
  change pull (tightTable F d) basis (tip j) (bud j) ≠ 0
  rw [pull_basis,(tight_alt r.valid).skew]
  exact neg_ne_zero.mpr z

theorem Rows.sleep_hidden (r : Rows M F d P u) (f : Focus M F d P H)
    (m : x ∈ engaged F P H s) (v : weight P s x = 0) :
    clip H (u s x) = 0 := by
  obtain ⟨j,rfl⟩ := f.sleep m v
  have a := (present_mem.mp (engaged_mem.mp m).1).2.2.2
  funext i
  rw [Pi.zero_apply]
  by_contra e
  obtain ⟨k,p⟩ := clip_ne e
  have u := ((r.vacant a _ v).ne _).mp p
  have eq : i = tip j := by simpa [basis] using u
  subst i
  exact k ⟨⟨j,rfl⟩,(engaged_mem.mp m).2⟩

theorem Rows.sleep_only (r : Rows M F d P u) (f : Focus M F d P H)
    (m : x ∈ engaged F P H s) (v : weight P s x = 0)
    (n : y ∈ floorSet F P H t s) (e : Edge (pull (tightTable F d) (u s)) x y) :
    y = leftOf x := by
  obtain ⟨j,rfl⟩ := f.sleep m v
  obtain ⟨l,_,b,c⟩ := present_mem.mp (engaged_mem.mp m).1
  obtain ⟨_,p,q⟩ := floor_mem.mp n
  obtain ⟨i,k,hi,hk,h⟩ := witness e
  have o : i = tip j := by simpa [basis] using ((r.vacant c _ v).ne i).mp hi
  subst i
  have nz := f.child (a := j) (engaged_mem.mp m).2 (mem_tip.mp b)
  obtain ⟨⟨a,u,g⟩,l,_⟩ := r.exposed c nz
  rw [← g] at l
  have k' := r.supports p _ _ hk
  rcases f.valid.sealed _ u _ (mem_tip.mp b) l _ (tight_edge.mp h).1 with i|i
  · rw [g] at i
    have z := r.unique c p i k'
    rw [← z] at e
    exact False.elim (e ((pull_alt (tight_alt r.valid) _).diag _))
  rw [i] at k'
  exact (r.owner (x := bud j) c p k').symm

theorem Rows.peel (r : Rows M F d P u) (f : Focus M F d P H) (z : Option (V T I R → K))
    {U : Finset (V T I R)} (k : U ⊆ engaged F P H s)
    (m : x ∈ engaged F P H s) (v : weight P s x = 0) (n : x ∉ U) :
    Observes (pull (tightTable F d) (u s)) (clip H ∘ u s) (arena H t (insert x U)) z ↔
    Observes (pull (tightTable F d) (u s)) (clip H ∘ u s) (arena H t U) z := by
  have a : arena H t (insert x U) ⊆ floorSet F P H t s := by
    rw [f.floor]
    exact arena_mono (insert_subset_iff.mpr ⟨m,k⟩)
  have b : arena H t (insert x U) \ doublet x = arena H t U := by
    rw [arena_insert]
    have e : Disjoint (doublet x) (arena H t U) := f.free m k n
    ext; grind
  have e : x ∈ arena H t (insert x U) := by rw [arena_insert]; simp [doublet]
  have h : leftOf x ∈ arena H t (insert x U) := by rw [arena_insert]; simp [doublet]
  have u := observes_leaf (rows := clip H ∘ u s) (z := z) (pull_alt (tight_alt r.valid) _) e h
    (r.sleep_edge f m v) (r.sleep_hidden f m v)
    (fun _ h => r.sleep_only f m v (a h))
  rw [← b]
  exact u

theorem Rows.prune (r : Rows M F d P u) (f : Focus M F d P H) (z : Option (V T I R → K)) :
    Observes (pull (tightTable F d) (u s)) (clip H ∘ u s) (floorSet F P H t s) z ↔
    Observes (pull (tightTable F d) (u s)) (clip H ∘ u s) (ground F P H t s) z := by
  let U := burning F P H s
  let D := engaged F P H s \ U
  have b (x) (m : x ∈ D) : weight P s x = 0 := by
    obtain ⟨h,n⟩ := mem_sdiff.mp m
    exact Nat.eq_zero_of_not_pos (fun a => n (mem_filter.mpr ⟨h,a⟩))
  have eq : engaged F P H s = D ∪ U := (sdiff_union_of_subset burning_sub).symm
  rw [f.floor,eq]
  suffices ∀ V ⊆ D, Observes (pull (tightTable F d) (u s)) (clip H ∘ u s)
      (arena H t (V ∪ U)) z ↔
      Observes (pull (tightTable F d) (u s)) (clip H ∘ u s) (ground F P H t s) z
      from this _ Subset.rfl
  intro W sub
  induction W using Finset.induction_on with
  | empty => simp only [empty_union]; rfl
  | @insert x W n ih =>
    obtain ⟨m,h⟩ := insert_subset_iff.mp sub
    rw [insert_union]
    exact (r.peel f z (union_subset (h.trans sdiff_subset) burning_sub)
      (mem_sdiff.mp m).1 (b _ m) (fun j => (mem_union.mp j).elim n (mem_sdiff.mp m).2)).trans (ih h)

theorem Focus.expose (_f : Focus M F d P H) (m : x ∈ ground F P H t s)
    (v : weight P s x = 0) : exposed H x := by
  rintro ⟨⟨j,rfl⟩,k⟩
  rcases mem_union.mp m with a|a
  · rcases (dais_mem.mp a).2 with ⟨i,_,e⟩|e
    · simp [root,tip] at e
    exact e k
  obtain ⟨y,b,w⟩ := mem_biUnion.mp a
  obtain ⟨n,_,p⟩ := burning_mem.mp b
  rcases doublet_mem.mp w with g|g
  · rw [← g] at p
    exact p.ne' v
  exact (blocks_mem.mp n).2.1.apart ⟨_,rfl⟩ g.symm

theorem Rows.expose (r : Rows M F d P u) (f : Focus M F d P H) (m : x ∈ ground F P H t s) :
    clip H (u s x) = u s x := by
  have a := (floor_mem.mp (f.ground_sub m)).2.1
  funext i
  by_cases e : u s x i = 0
  · classical simp [clip,e]
  apply clip_eq
  rcases (Nat.zero_le (weight P s x)).eq_or_lt with k|k
  · have h : i = x := by simpa [basis] using ((r.vacant a s k.symm).ne i).mp e
    subst i
    exact f.expose m k.symm
  exact fun h => r.visible a _ k _ e h.1

theorem Rows.ground_iff (r : Rows M F d P u) (f : Focus M F d P H) (z : Option (V T I R → K)) :
    Dressed (tightTable F d) (u s) (floorSet F P H t s) (z.map (clip H)) ↔
      Dressed (tightTable F d) (u s) (ground F P H t s) z := by
  have e : Dressed (tightTable F d) (u s) (floorSet F P H t s) (z.map (clip H)) ↔
      Observes (pull (tightTable F d) (u s)) (clip H ∘ u s) (floorSet F P H t s) z := by
    cases z with
    | none => rfl
    | some z => simp only [Dressed,Option.map_some,Observes,Function.comp_apply,clip_test]
  rw [e,r.prune f z]
  exact observes_congr (pull_alt (tight_alt r.valid) _) (pull_alt (tight_alt r.valid) _)
    (fun _ _ _ _ => rfl) (fun _ m => r.expose f m)

end
end FastLDMI.Blocking.Regions
