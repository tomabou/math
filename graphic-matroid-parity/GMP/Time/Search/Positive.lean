import GMP.Time.Search.Append

/-!
# Positive cuts of the numerical search

The date gap at a row is obtained from its immediate parent, including
the possibility that both cuts were created in the current round. No
positivity assumption is made about the outermost recorded cuts.
-/

namespace GMP.Search.Cuts.Family

open GMP.Graphic UMP.HI Names Ordered.Input Finset

variable {V : Type} {f : Family V} {t : State V Bit} {p : Token V} {x z b : V} {i j k : ℕ}

def limit (f : Family V) (k : ℕ) (i : ℕ) : ℕ :=
  ((f.parent (.wall i)).map fun a => (f.row a).round).getD k

def keep (f : Family V) (k : ℕ) (i : ℕ) := i < f.size ∧ (f.row i).round < f.limit k i

instance (f : Family V) (k i : ℕ) : Decidable (f.keep k i) := by unfold keep; infer_instance

variable [DecidableEq V] [Fintype V] {c : Config V}

structure Dated (f : Family V) (c : Config V) (t : State V Bit) (k : ℕ) : Prop
    extends Sound f t where
  clock : (c.frozen t k).Clock (c.view t).time
  covered : ∀ H ∈ t.cuts, ∀ x ∈ H, t.labeled x = true
  single : ∀ e ∈ t.dummy, ∀ u ∈ t.dummy, e.2 = u.2 → e = u
  split : ∀ H ∈ t.cuts, UMP.Frozen.Chart.TipCut t.dummy H

namespace Sound

variable (r : Sound f t)
include r

theorem strict (hi : i < f.size) (hj : j < f.size) :
    f.above (.wall i) j ↔ (f.row i).members ⊂ (f.row j).members := by
  constructor
  · rintro ⟨sub,ne⟩
    refine ⟨sub,fun rev => ne (congrArg Token.wall (r.distinct hi hj ?_))⟩
    exact Finset.Subset.antisymm sub rev
  rintro ⟨sub,ne⟩
  exact ⟨sub,fun h => ne (Token.wall.inj h ▸ Finset.Subset.refl _)⟩

theorem maximal (hi : i < f.size) (e : f.parent (.wall i) = none)
    (c : Config V) (k : ℕ) : (c.frozen t k).Top (f.row i).members := by
  intro H mem sub
  obtain ⟨j,hj,rfl⟩ := (r.range _).mp mem
  by_cases same : i = j
  · rw [same]
  obtain ⟨u,h,_⟩ := r.least _ (show f.active (.wall i) from hi) j hj
    ⟨sub,fun q => same (Token.wall.inj q)⟩
  rw [e] at h; contradiction

theorem parent_of (hi : i < f.size) (e : f.parent (.wall i) = some j)
    (c : Config V) (k : ℕ) :
    (c.frozen t k).Parent (f.row i).members (f.row j).members := by
  obtain ⟨hj,up⟩ := r.below (.wall i) hi _ e
  refine ⟨(r.strict hi hj).mp up,?_⟩
  intro H mem sub
  obtain ⟨a,ha,rfl⟩ := (r.range _).mp mem
  obtain ⟨u,h,le⟩ := r.least _ (show f.active (.wall i) from hi) a ha ((r.strict hi ha).mpr sub)
  exact Option.some.inj (h.symm.trans e) ▸ le

end Sound

namespace Dated

variable (r : Dated f c t k)
include r

theorem labeled (hi : i < f.size) : t.labeled (f.row i).tip = true :=
  r.covered _ (r.member hi) _ (r.records i hi).2.2.1

theorem weight (hi : i < f.size) : (c.frozen t k).weight (f.row i).members =
    (f.limit k i : ℤ) - (f.row i).round := by
  have ti := (r.records i hi).1
  cases e : f.parent (.wall i) with
  | none =>
    have gap := (r.clock.top _ (r.member hi) (r.maximal hi e c k)).2
    change 2*(t.tick _ : ℤ)+1 = 2*(k : ℤ)+1 - 2*(c.frozen t k).weight (f.row i).members at gap
    rw [limit,e,ti]
    simp only [Option.map_none,Option.getD_none]
    omega
  | some j =>
    have hj := (r.below (.wall i) hi _ e).1
    have gap := (r.clock.parent _ (r.member hi) _ (r.member hj) (r.parent_of hi e c k)).2
    change 2*(t.tick (f.row i).members : ℤ)+1 = 2*(t.tick (f.row j).members : ℤ)+1 -
      2*(c.frozen t k).weight (f.row i).members at gap
    rw [limit,e,ti]
    simp only [Option.map_some,Option.getD_some,(r.records j hj).1]
    omega

theorem positive (hi : i < f.size) :
    (f.row i).members ∈ (c.frozen t k).positivePart.cuts ↔ f.keep k i := by
  rw [UMP.Frozen.Chart.positivePart,mem_filter,r.weight hi]
  have mem : (f.row i).members ∈ (c.frozen t k).cuts := r.member hi
  simp only [keep,hi,mem,true_and]
  omega

theorem range_pos (H : Finset V) :
    H ∈ (c.frozen t k).positivePart.cuts ↔ ∃ i, f.keep k i ∧ (f.row i).members = H := by
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := (r.range _).mp (mem_filter.mp h).1
    exact ⟨i,(r.positive hi).mp h,rfl⟩
  rintro ⟨i,a,rfl⟩
  exact (r.positive a.1).mpr a

theorem others (hi : i < f.size) {u : V × V} (h : u ∈ t.dummy)
    (ne : u ≠ ((f.row i).tip,(f.row i).bud)) :
    u.1 ∈ (f.row i).members ↔ u.2 ∈ (f.row i).members := by
  obtain ⟨q,_,_,_,whole⟩ := r.split _ (r.member hi)
  obtain ⟨_,pair,inside,out⟩ := r.records _ hi
  have e : ((f.row i).tip,(f.row i).bud) = q :=
    by_contra fun diff => out ((whole _ pair diff).mp inside)
  exact whole u h (ne ∘ (·.trans e.symm))

end Dated
end GMP.Search.Cuts.Family
