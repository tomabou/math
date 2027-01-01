import FastLDMI.HI.ProjectPrice

/-!
# Certified frozen shell

This is the entry point for blocking. The full weight-free problem
supplies the alternating physical table and the three finite axes.
At success we return a shortest support and the start-of-round shell,
with all nonsplit auxiliary pairs removed.
-/
namespace FastLDMI.HI
open LDMI Finset Frozen

variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
    [Field K] [Fintype T] [Fintype I] [Fintype R]
    {F : Frozen T I R K} {B : Mat (V T I R) K}
    {M : Mat (Axes T I) K} {d : ℕ} {time : R → ℕ}

theorem Prepared.project_valid (p : Prepared F M d time) (r : Remnant F M time B F.keep) :
    (F.project B F.keep).Valid M d := by
  refine ⟨r.same,p.project_safe r,?_,p.trim_distinct _,?_,?_,?_,fun _ m => retained m,
    fun _ m => r.same.alt.flip (r.bank.contact _ m),fun _ m _ n => r.bank.tips r.same.alt m n,
    ?_,?_⟩
  · intro e he
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp he
    exact p.positive u hu
  · intro e he v hv
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp he
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hv
    rcases p.laminar _ hu _ ht with a|a|a
    · exact .inl (trim_mono a)
    · exact .inr (.inl (trim_mono a))
    exact .inr (.inr (a.mono inter_subset_left inter_subset_left))
  · intro e he
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp he
    simp only [trimEdge,real_trim]
    exact p.inhabited _ hu
  · intro e he v hv lt
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp he
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hv
    simp only [trimEdge,real_trim]
    exact p.growth _ hu _ ht ⟨(p.trim_subset hu ht).mp lt.1,fun s => lt.2 (trim_mono s)⟩
  · intro e he j m t y edge
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp he
    rcases r.sealed _ hu _ m (mem_trim.mp t).1 _ edge with a|a
    · exact .inl (mem_trim.mpr ⟨a,r.support _ _ (r.same.alt.flip edge)⟩)
    exact .inr a
  intro e he j s
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp he
  obtain ⟨split,m⟩ := splits_trim.mp s
  have b := p.span _ hu _ split
  simp only [trimEdge,p.project_atCut hu,project_level (mem_tip.mpr m)]
  refine ⟨b.1,b.2.1,fun x hx => ?_⟩
  rw [project_level (mem_trim.mp hx).2]
  exact b.2.2 _ (mem_trim.mp hx).1

def Frozen.shell (F : Frozen T I R K) (axis : Axis R) : Frozen T I R K :=
  let keep := F.keep
  F.project (F.delete keep axis.indices) keep

theorem Prepared.shell (p : Prepared F M d time) (axis : Axis R)
    (clock : time = orderOf axis) :
    (F.shell axis).Valid M d ∧ (F.shell axis).Grades d := by
  have r := p.done axis clock
  exact ⟨p.project_valid r,project_grades p.grades r.sub⟩

variable [DecidableEq K]

def Schedule.shortest (z : Schedule T I R) (M : Mat (Axes T I) K) :
    Option (Victory T I × Frozen T I R K) :=
  match z.capture M with
  | none => none
  | some (w,S) => some (w,S.freeze.shell z.reserve)

def Certified (M : Mat (Axes T I) K) :
    Option (Victory T I × Frozen T I R K) → Prop
  | none => (plain M univ).stopped
  | some (w,F) => w.Valid M ∧ F.Valid M w.distance ∧ F.Grades w.distance

theorem Schedule.certified (z : Schedule T I R) (room : 2 * Fintype.card I < Fintype.card R)
    (alt : Alt M) : Certified M (z.shortest M) := by
  have h := z.captured room alt
  rw [shortest]
  cases e : z.capture M with
  | none =>
    rw [e] at h
    exact h
  | some p =>
    rcases p with ⟨w,S⟩
    rw [e] at h
    obtain ⟨v,eq,g,paid⟩ := h
    have shell := (g.prepared paid).shell z.reserve rfl
    rw [eq] at shell
    exact ⟨v,shell⟩

end FastLDMI.HI
