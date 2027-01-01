import FastLDMI.Blocking.Pipe.Tree.Posted

/-! An archived prefix plus groups added since the last search. -/

namespace FastLDMI.Blocking.Tree
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Micro Arms Arms.Dag Polar Finset
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags mask compact)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section

variable {K : Type} [Field K] [DecidableEq K]
  {N m n k b c t h j i r q z ℓ C G L M a : ℕ} {x : Curve.Schedule} {d : Curve.Sizes}
  {θ : MM.Kernels} {u v : Fin N} {A B : Sq K N} {S P T R U H : Finset (Fin N)}

variable {X Y : Group N K} {stack list₀ : List (Group N K)}
  {g : Fin N → Fin N} {z₀ z₁ : Physical N K} {p₀ : Fin N → K} {F : TF.Book (Fin N) K n}
  {axis : Axis (Fin N)}

open Group

variable {lo hi p r₀ : ℕ} {D E : List (Zone N K)} {ll rr : List (Group N K)}
  {W : Zone N K} {z₂ : Physical N K}

variable {f f₁ f₂ : Forecast N K} {y y₁ y₂ : Stack N K} {t₀ : Trial N K}
  {quota acc : ℕ} {items : List (Record N K)}

variable {s s' : Sheet N} {e e' : Record N K} {w : ℕ} {r₁ : Authority N K}

structure Residency (A : Sq K N) (S : Finset (Fin N)) (ll : List (Group N K))
    (p a b : ℕ) (Z : Table N K) (L : Finset (Fin N)) : Prop where
  split : ∃ old new, ll = old ++ new ∧ Placed p a old ∧ Placed a b new ∧
    L = domain S old ∧ Interactions Z S A old

theorem Residency.before {Z : Table N K} (r : Residency A S ll p a b Z T) : a ≤ b := by
  obtain ⟨_,_,_,_,w,_⟩ := r.split
  exact w.proper

theorem Residency.insertions {Z : Table N K} (r : Residency A S ll p a b Z T)
    (a₀ : Agenda g A B k p q S ll b z₀ f) (m : Materialized s S f.columns)
    (d : R ⊆ T) :
    Active.Insertions Z (sheetRaw s f.finish.table) S T R
      (available s) (ids N a f.finish.date).value.toFinset := by
  obtain ⟨old,new,rfl,v,w,rfl,y⟩ := r.split
  have h := a₀.start
  have z : Scene s S (old++new) b f.finish.date f.columns p :=
    ⟨h.placed,h.physical,a₀.le,a₀.finish.le,m.view a₀.manifest h.physical,a₀.manifest⟩
  have l := h.stock.extend h.placed h.le a₀.extend
  have i := z.reference (fun _ d => (l _ d).stored) a₀.finish.array.rep
  have u := i.restrict (T:=S) Subset.rfl (List.subset_append_left old new)
  refine ⟨?_,?_,?_⟩
  · intro j k
    apply z.contained
    simpa only [domain,label_append,mem_union] using
      (mem_union.mp k).imp id (fun h => Or.inl (b:=j ∈ labelsOf new) h)
  · intro j k
    obtain ⟨g,c⟩ := mem_sdiff.mp k
    have t := m.active_interval a₀.manifest a₀.finish.le g (fun t => c (mem_union_left _ t))
    rw [List.mem_toFinset,mem_ids (w.proper.trans a₀.le) a₀.finish.le]
    refine ⟨?_,t.1⟩
    by_cases e : j.val < b
    · have a := t.2 e
      rw [label_append] at a
      exact (w.between h.le ((mem_union.mp a).resolve_left (fun i => c (mem_union_right _ i)))).1
    exact w.proper.trans (le_of_not_gt e)
  intro j t k y₀
  obtain ⟨v₁,v₂⟩ := mem_sdiff.mp t
  by_cases g : k ∈ R
  · rw [if_pos g]
    exact u.identical y ((mem_union.mp v₁).resolve_left v₂) (d g)
  rw [if_neg g]
  have o := (mem_union.mp y₀).resolve_left g
  rw [List.mem_toFinset,mem_ids (w.proper.trans a₀.le) a₀.finish.le] at o
  exact z.active.upper _ _ _ (le_of_lt ((v.domain (w.proper.trans h.le) h.physical j v₁).trans_le o.1))

end
end FastLDMI.Blocking.Tree
