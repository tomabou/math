import GMP.Time.Search.DepotExpansion

/-!
# Strict ancestry of rows born in one activation
-/

namespace GMP.Search.Depot

open GMP.Cluster hiding Shape
open GMP.Cost hiding keep
open GMP.Queries.Digit
open GMP.Search.Geometry hiding Site

open Wire Wire.Piece Wire.Locker
open Atlas
open scoped Classical
attribute [local irreducible] roll slice bisect tag
variable {a : Site} {K N H i j d t : ℕ} {g : Rates} {u₀ u₁ : Pin} {x' : Tickets} {y₀ y₁ y₂ : Batch} {E F : Piece → Pin → Prop} {z z' : Rack} {w : Canopy.Plan} {k : TypeId} {y : Pattern}  {q : Ink} {x : Tickets} {y' : Batch}  {m : Canopy.Store} {b : Site} {idx : VEB.Index} {c n : ℕ} {f : Four} {p l : Piece} {v : Mini.Kit} {r : Vectors.Array2} {L : List Piece} {u : Rows} {o : Parcel.Directory} {T : ℕ}

/-- A heavy leaf has already seen a terminal since its creation. Hence
two cuts during the same admission can never split a parent and its
new child. -/
structure Ranked (g : Rates) (z : Rack) : Prop where
  parent : ∀ i, z.site.tree.node i → z.site.tree.parent i ≠ 0 →
    z.site.tree.birth (z.site.tree.parent i) < z.site.tree.birth i
  paid : ∀ i, z.site.tree.leaf i → g.threshold ≤ (z.tokens i).length →
    ∃ p ∈ z.history, z.site.tree.birth i ≤ p.time

theorem Cut.ranked (q : Cut g z i w) (m : Canopy.Store) (b : VEB.Index)
    (r : Ranked g z) : Ranked g (settled z i w m b) := by
  let s := z.site.expand i w
  constructor
  · change ∀ j, s.tree.node j → s.tree.parent j ≠ 0 →
      s.tree.birth (s.tree.parent j) < s.tree.birth j
    intro j u y
    by_cases e : z.site.tree.node j
    · have f : s.tree.parent j = z.site.tree.parent j := q.adjust.parent _ e.2
      have a : z.site.tree.parent j ≠ 0 := f ▸ y
      have t := q.tile.proper
      have d := (t.parent e (fun h => a (h.symm ▸ t.root_parent))).1
      rw [f,q.adjust.birth _ d.2,q.adjust.birth _ e.2]
      exact r.parent j e a
    obtain ⟨p,v,zp⟩ := r.paid i q.leaf q.heavy
    have s' : z.site.created (z.site.expand i w) j := ⟨u,e⟩
    rw [q.parent s',q.adjust.birth _ q.leaf.1.2,Site.created_birth q.leaf.1 s']
    exact zp.trans_lt (q.now.2 _ v)
  intro j l h
  change g.threshold ≤ (labels (z.site.expand i w) j
    (keep (z.site.expand i w) j z.history)).length at h
  rcases leaf_cases (v:=w) q.leaf.1 l with ⟨a,_⟩|⟨t,u,rfl⟩
  · rw [Frame.keep q.adjust.toPrefix a.1,Frame.labels q.adjust.toPrefix a.1] at h
    obtain ⟨p,v,zp⟩ := r.paid j a h
    exact ⟨p,v,(q.adjust.birth _ a.1.2).le.trans zp⟩
  exact ((q.free (q.child u)).not_ge h).elim

theorem Cuts.ranked (h : Cuts g c z x y₀ z' x' y₁)
    (r : Ranked g z) : Ranked g z' := by
  induction h with
  | nil => exact r
  | step _ _ _ q _ _ ih => exact q.ranked _ _ ih

theorem Admits.ranked (h : Admits g p z x y₀ z' x' y₁)
    (r : Ranked g z) : Ranked g z' := by
  cases h with
  | @add s _ _ _ rows _ cuts a _ _ =>
    refine ⟨(cuts.ranked r).parent,?_⟩
    intro i y _
    exact ⟨p,List.mem_append.mpr (.inr (List.mem_singleton_self _)),a.1 _ y.1⟩

variable {s : Store} {h : ℕ} {f' : Film}

theorem initial_ranked (u : Ready g (initial s g.clusters f' h m idx) v r) :
    Ranked g (initial s g.clusters f' h m idx) := by
  constructor
  · intro i n h
    rw [Session.only n,u.valid.tiling.proper.root_parent] at h
    contradiction
  intro i _ x
  change g.threshold ≤ 0 at x
  have := u.enough
  omega

end GMP.Search.Depot

/-!
# A witness in every retired cell
-/

namespace GMP.Search.Depot

open GMP.Cluster hiding Shape
open GMP.Cost hiding keep
open GMP.Queries.Digit
open GMP.Search.Geometry hiding Site

open Wire Wire.Piece Wire.Locker
open Atlas
open scoped Classical
attribute [local irreducible] roll slice bisect tag
variable {a : Site} {K N H i j d t : ℕ} {g : Rates} {u₀ u₁ : Pin} {x' : Tickets} {y₀ y₁ y₂ : Batch} {E F : Piece → Pin → Prop} {z z' : Rack} {w : Canopy.Plan} {k : TypeId} {y : Pattern}  {q : Ink} {x : Tickets} {y' : Batch}  {m : Canopy.Store} {b : Site} {idx : VEB.Index} {c n : ℕ} {f : Four} {p l : Piece} {v : Mini.Kit} {r : Vectors.Array2} {L : List Piece} {u : Rows} {o : Parcel.Directory} {T : ℕ}

def Counted (z : Rack) : Prop :=
  ∀ i, z.site.tree.node i → 0 < z.site.tree.base i → z.site.large i

theorem Cut.counted (q : Cut g z i w) (m : Canopy.Store) (b : VEB.Index)
    (r : Counted z) : Counted (settled z i w m b) := by
  intro j h t
  change 0 < (z.site.tree.split i w).base j at t
  by_cases e : z.site.tree.node j
  · change (z.site.expand i w).large j
    rw [Site.large,q.adjust.place e.2,q.adjust.board]
    by_cases l : i = j
    · subst j
      exact q.large
    rw [Canopy.Tree.base_old e.2 l] at t
    exact r j e t
  obtain ⟨d,k,rfl⟩ := (Site.created_iff (w:=w) q.leaf.1).mp ⟨h,e⟩
  rw [Canopy.Tree.base_new k] at t
  exact (lt_irrefl _ t).elim

theorem Cuts.counted (h : Cuts g c z x y₀ z' x' y₁)
    (r : Counted z) : Counted z' := by
  induction h with
  | nil => exact r
  | step _ _ _ q _ _ ih => exact q.counted _ _ ih

theorem Admits.counted (h : Admits g p z x y₀ z' x' y₁)
    (r : Counted z) : Counted z' := by
  cases h with
  | add _ _ cuts _ _ _ => exact cuts.counted r

theorem initial_counted (s : Store) (K h : ℕ) (f : Film) (m : Canopy.Store) (idx : VEB.Index) :
    Counted (initial s K f h m idx) := by
  intro j n t
  rw [Session.only n] at t
  exact (lt_irrefl 0 t).elim

end GMP.Search.Depot

/-!
# A polynomial bound on the largest relay row number
-/

namespace GMP.Search.Depot

open GMP.Cluster hiding Shape
open GMP.Cost hiding keep
open GMP.Queries.Digit
open GMP.Search.Geometry hiding Site

open Wire Wire.Piece Wire.Locker
open Atlas
open scoped Classical
attribute [local irreducible] roll slice bisect tag
variable {a : Site} {K N H i j d t : ℕ} {g : Rates} {u₀ u₁ : Pin} {x' : Tickets} {y₀ y₁ y₂ : Batch} {E F : Piece → Pin → Prop} {z z' : Rack} {w : Canopy.Plan} {k : TypeId} {y : Pattern}  {q : Ink} {x : Tickets} {y' : Batch}  {m : Canopy.Store} {b : Site} {idx : VEB.Index} {c n : ℕ} {f : Four} {p l : Piece} {v : Mini.Kit} {r : Vectors.Array2} {L : List Piece} {u : Rows} {o : Parcel.Directory} {T : ℕ}

/-- Sentinel and root, then five children per occupied depth and leaf rank. -/
def volume (g : Rates) := 2+(g.size+1)*((Parcel.roof g.height+1)*5)

abbrev Label (g : Rates) := Fin (g.size+1) × Fin (Parcel.roof g.height+1) × Fin 5

def Names (g : Rates) (z : Rack) (i : ℕ) (t : Label g) :=
  ∃ j, z.site.tree.node j ∧ regionAt z.site.board z.site.tree j t.1 ∧
    z.site.tree.depth j = t.2.1 ∧ i = z.site.tree.base j + t.2.2

variable {E : Posts}

theorem label_exists (b : Counted z) (h : Wired g z E)
    (k : 2 ≤ i) (n : i < z.site.tree.count) :
    ∃ t, Names g z i t := by
  have v : z.site.tree.node i := ⟨by omega,n⟩
  have l := h.good.tiling
  obtain ⟨p,d,w,r⟩ := l.proper.parent v (by omega)
  have split := ((l.proper.family _ _ p v).mp rfl).1
  obtain ⟨e,f⟩ := (b _ p split).exists
  have q := f.1.2.trans_le (h.good.layout.range _ (l.valid _ p).top).2.2
  have u := l.cap h.good.layout p
  exact ⟨(⟨e,q⟩,⟨_,Nat.lt_succ_of_le u⟩,⟨d,w⟩),_,p,f,rfl,r⟩

theorem names_inj (h : Wired g z E) {t : Label g}
    (s : Names g z i t) (m : Names g z j t) : i = j := by
  obtain ⟨u,p,e,q,rfl⟩ := s
  obtain ⟨v,r,f,w,rfl⟩ := m
  rw [h.good.tiling.unique p r (q.trans w.symm) e f]

theorem Counted.bound (b : Counted z) (h : Wired g z E) :
    z.site.tree.count ≤ volume g := by
  have l : ∀ i : Fin (z.site.tree.count-2), ∃ t, Names g z (i.val+2) t := by
    intro i
    exact label_exists b h (by omega) (by omega)
  choose f valid using l
  have e : Function.Injective f := by
    intro i j w
    have v := valid i
    rw [w] at v
    exact Fin.ext (Nat.add_right_cancel (names_inj h v (valid j)))
  have k := Fintype.card_le_of_injective _ e
  simp only [Label,Fintype.card_prod,Fintype.card_fin] at k
  unfold volume
  omega

end GMP.Search.Depot

