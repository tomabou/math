import GMP.Time.Search.AtlasSpan

/-!
# Each internal region is owned by its least mark
-/

namespace GMP.Search.Atlas

open GMP.Cluster hiding Shape
open GMP.Cost GMP.Queries.Digit GMP.Search.Geometry

variable {s : GMP.Cluster.Store} {p : Tree} {K N H i j e : ℕ}

open Cliff

structure Report (s : Store) (p : Tree) (a : Four) (h : ℕ) (owns : ℕ → Prop)
    (l : List Zone) : Prop where
  valid : ∀ z ∈ l, Legal s p a h z
  simple : (l.flatMap (parents p)).Nodup
  exact : ∀ i, i ∈ l.flatMap (parents p) ↔ branch s p a i ∧ owns (score s p a i).2

variable {a : Four} {t h : ℕ} {l r : List Zone}

theorem Track.cover (w : Track s K H p a t i h)
    (q : ∃ j ≥ p.depth i, w.strip.Trail 0 l j) : Report s p a h (· = t) l := by
  obtain ⟨j,u,v⟩ := q
  refine ⟨fun z m => w.validZone (v.valid z m), v.unique w.simple w.expands,?_⟩
  intro y
  rw [v.cover u w.expands]
  constructor
  · rintro ⟨d,b,c,m,rfl⟩
    cases d with
    | zero => omega
    | succ d =>
      exact ⟨⟨w.tile.proper.ancestor w.leaf.1.2 c,w.tile.proper_branch w.leaf.1 c,
        w.active c⟩,m⟩
  rintro ⟨⟨n,d,m⟩,u⟩
  have z := (leader_eq n m).2
  rw [u] at z
  obtain ⟨k,e,g⟩ := w.tile.owner_path w.leaf n w.present z
  refine ⟨k,?_,e,?_,g⟩
  · by_contra! q
    have k0 : k = 0 := by omega
    subst k
    change i = y at g
    rw [← g,w.leaf.2] at d
    omega
  change (score s p a (p.up i k)).2 = t
  rwa [g]

theorem Report.merge {f g r' : ℕ → Prop} (u : Report s p a h f l) (v : Report s p a h g r)
    (off : ∀ t, f t → ¬g t) (join : ∀ t, r' t ↔ f t ∨ g t) :
    Report s p a h r' (l ++ r) := by
  refine ⟨fun z m => (List.mem_append.mp m).elim (u.valid z) (v.valid z),?_,?_⟩
  · rw [List.flatMap_append,List.nodup_append]
    refine ⟨u.simple,v.simple,?_⟩
    rintro i x j y rfl
    exact off _ ((u.exact i).mp x).2 ((v.exact i).mp y).2
  intro i
  rw [List.flatMap_append,List.mem_append,u.exact,v.exact,join,and_or_left]

end GMP.Search.Atlas

