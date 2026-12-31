import Rank2.Internal.AuditTicket

/-! Array representations for the two sparse trees maintained during
an exposure. The initial tree on a pair and adding a new leaf use
one pointer assignment. A global tree may be re-rooted once, by
a separate invocation of the charged dense sweep. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Audit.Play
open Internal.Cut Expose.Play Expose.Device
open Internal.Bridge (frames)
open scoped Classical

variable {m d n b i : ℕ} {E : Grow.Relation m} {X Y : Set (Fin m)}
  {x y u v r t : Fin m} {p : Grow.Parent m}
  {G : Roads m} {T : Span X} {f : Gear d m (frames m)} {P : Claim m}

structure Recorded (T : Span X) (x : Fin m) where
  parent : Grow.Parent m
  known : T.arcs = Grow.links parent
  valid : Grow.Forest (Graph T.arcs) {x} X parent

structure Directed (N : Net x r y) where
  parent : Grow.Parent m
  known : N.arcs = Grow.arcs parent

def record (a : Grow.Forest E {x} X p) : Recorded a.span x :=
  ⟨p,rfl,⟨a.roots,a.off,a.fixed,a.up,fun _ h =>
    (Grow.links_iff ..).mpr (.inl ((Grow.arc_iff ..).mpr ⟨rfl,h⟩)),a.reaches⟩⟩

theorem recenter (s : Recorded G x) (r : Fin m)
    (hk : ∀ q : Grow.Parent m, Grow.Forest (Graph G.arcs) {r} Set.univ q → game f G i b P) :
    game f G i (m*m+b) P := by
  have hr : Reaches Set.univ {r} (Graph G.arcs) :=
    fun T ht hu he => G.linked.edge ht ⟨r,hu rfl⟩ he
  rw [s.known] at hr
  refine Dispatch.pay r (s := Dispatch.sweep _ r (Graph (Grow.links s.parent)) Set.univ {r})
    (S := Grow.Forest (Graph (Grow.links s.parent)) {r} Set.univ) ?_ ?_
  · intro K _ _ g u W _
    exact Dispatch.sweep_ok g u r hr (Set.subset_univ _)
  intro q hq
  rw [← s.known] at hq
  exact hk q hq

theorem cross {N : Net x r y} (a : Directed N)
    (hx : x ∈ X) (hy : y ∈ X) (hr : r ∉ X) (hne : X ≠ {r}ᶜ)
    (hk : ∀ u ∈ X, ∀ t ∉ X, t ≠ r → (u,t) ∈ N.arcs → game f G i b P) :
    game f G i (m+b) P := by
  let Y := ({r}ᶜ : Set (Fin m)) \ X
  have hd : Disjoint X Y := Set.disjoint_left.mpr (fun _ t h => h.2 t)
  obtain ⟨u,hu,t,ht,htr,he⟩ := N.cross hx hy hr hne
  rw [a.known] at he
  have hs : Grow.cutEdge a.parent X Y false u t := ⟨hu,⟨htr,ht⟩,.inl he⟩
  refine Dispatch.pay x (s := Dispatch.cut _ x a.parent X Y false)
    (S := fun z => Grow.cutEdge a.parent X Y false z.1 z.2) ?_ ?_
  · intro K _ _ g e W _
    exact Dispatch.cut_ok g e x hd hs
  rintro ⟨u,t⟩ ⟨hu,ht,h⟩
  apply hk u hu t ht.2 ht.1
  rw [a.known]
  exact h.resolve_right (by simp)

theorem border (a : Recorded T x) (hs : Y ⊆ X) (hn : Y.Nonempty) (he : Y ≠ X)
    (hk : ∀ u ∈ Y, ∀ v ∈ X \ Y, (u,v) ∈ T.arcs → game f G i b P) :
    game f G i (m+b) P := by
  have hd : Disjoint Y (X \ Y) := Set.disjoint_left.mpr (fun _ t h => h.2 t)
  obtain ⟨u,hu,v,hv,e⟩ := T.linked.edge hs hn he
  rw [a.known] at e
  have hy : Grow.cutEdge a.parent Y (X \ Y) true u v :=
    ⟨hu,hv,((Grow.links_iff ..).mp e).imp_right (fun t => ⟨rfl,t⟩)⟩
  refine Dispatch.pay x (s := Dispatch.cut _ x a.parent Y (X \ Y) true)
    (S := fun z => Grow.cutEdge a.parent Y (X \ Y) true z.1 z.2) ?_ ?_
  · intro K _ _ g d W _
    exact Dispatch.cut_ok g d x hd hy
  rintro ⟨u,v⟩ ⟨hu,hv,h⟩
  apply hk u hu v hv
  rw [a.known]
  exact (Grow.links_iff ..).mpr (h.imp_right And.right)

end Rank2.Audit.Play
