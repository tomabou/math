import Tests.UniqueRows
import Tests.UniquePost

/-!
# Preserving uniqueness at each change of the directed graph

The stronger invariant concerns the same posts, archive, tree
changes and arc relation as the search. It does not require
distinct copies of an arc to have distinct names.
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
variable {a : Site} {K N H i j d t c : ℕ} {g : Rates} {x x' : Tickets}
    {y y₀ y₁ : Batch} {E F : Posts} {z z' : Rack} {w : Canopy.Plan}
    {m : Canopy.Store} {idx : VEB.Index} {p l o : Piece} {v : Mini.Kit}
    {r : Vectors.Array2} {u : Rows} {Q : Pin → Prop}

structure Exclusive (g : Rates) (z : Rack) (E : Posts) : Prop
    extends Wired g z E where
  simple : ∀ p ∈ z.history, SimplePost z.site g.size p (E p)
  separate : ∀ p ∈ z.history, ∀ l ∈ z.history, Unshared z E p l

namespace Exclusive

variable {s : Store} {h : ℕ} {f' : Film}

theorem base (u : Ready g (initial s g.clusters f' h m idx) v r) :
    Exclusive g (initial s g.clusters f' h m idx) (fun _ _ => False) :=
  ⟨initial_wired u,(fun _ l => nomatch l),fun _ l => nomatch l⟩

variable (a₀ : Exclusive g z E)
include a₀

theorem source (m : p ∈ z.history) (d : p.src = true) :
    Site.Simple.Source z.site p.time p.rank p.col (E p) := by
  simpa [SimplePost,d] using a₀.simple p m

theorem sink (m : p ∈ z.history) (d : p.src = false) :
    Site.Simple.Sink z.site g.size p.time p.path p.row (E p) := by
  simpa [SimplePost,d] using a₀.simple p m

theorem cut (t : Cut g z i w) (m : Canopy.Store) (b : VEB.Index) :
    Exclusive g (settled z i w m b) (lift z.site (z.site.expand i w) E) := by
  refine ⟨t.wired a₀.toWired m b,?_,?_⟩
  · intro p h
    change p ∈ z.history at h
    change SimplePost (z.site.expand i w) g.size p _
    cases d : p.src with
    | true =>
      simp only [SimplePost,d,ite_true]
      apply (a₀.source h d).fork t.adjust.toGraft (t.age h)
      intro v
      simp [lift,inherited,d]
    | false =>
      simp only [SimplePost,d,Bool.false_eq_true,ite_false]
      apply (a₀.sink h d).fork t.adjust
        (a₀.good.expand t.leaf t.balance t.now.1) (t.age h)
      intro v
      simp [lift,inherited,d]
  exact fun p s l q => (a₀.separate p s l q).cut t a₀.toWired s q m b

theorem register (b : Ready g (z.withPiece u p) v r)
    (d : z.okay p.time) (e : SimplePost z.site g.size p Q) :
    Exclusive g (z.withPiece u p) (install E p Q) := by
  have w := a₀.toWired.register b d e.joined
  refine ⟨w,?_,?_⟩
  · intro l x
    rcases List.mem_append.mp x with h|h
    · rw [old_install d h]
      exact a₀.simple l h
    rw [List.mem_singleton.mp h]
    simpa [install,Rack.withPiece] using e
  intro i m j n
  by_cases t : i=p ∨ j=p
  · apply Unshared.recent w m n
    rcases t with rfl|rfl
    · exact .inl d.1
    exact .inr d.1
  have m' : i ∈ z.history := (List.mem_append.mp m).resolve_right
    (fun y => t (.inl (List.mem_singleton.mp y)))
  have n' : j ∈ z.history := (List.mem_append.mp n).resolve_right
    (fun y => t (.inr (List.mem_singleton.mp y)))
  exact (a₀.separate i m' j n').register m' n' d u Q

theorem stage (q : Cuts g c z x y₀ z' x' y₁) :
    ∃ F, Exclusive g z' F ∧ Staged c z z' E F y₀ y₁ := by
  induction q with
  | nil =>
    refine ⟨E,a₀,mute,same _,by simp [mute],?_⟩
    exact fun _ _ e => e.elim
  | step m idx _ cut r added ih =>
    obtain ⟨G,y,R,w,t,d⟩ := ih
    refine ⟨_,y.cut cut m idx,fun u v => R u v ∨ _,w.join added (fun _ _ => Iff.rfl),?_,?_⟩
    · intro u v
      rw [cut.extra_iff,t,or_assoc]
    intro u v e
    rcases e with b|a
    · exact (d _ _ b).imp (Frame.dawn cut.adjust.toPrefix) (Frame.dawn cut.adjust.toPrefix)
    rw [← r]
    exact cut.dawn y.toWired a

end Exclusive

end GMP.Search.Depot
