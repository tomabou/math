import Tests.Exclusive

/-!
# The operation which actually posts the directed arcs

The strengthened certificate is proved about the value and the
cost of `Depot.enter`.  The proof can be iterated starting with
`Exclusive.base` and the state produced by `Depot.build_spec`.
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

namespace Exclusive

variable (a₀ : Exclusive g z E)
include a₀

theorem arcs (b : Ready g (z'.withPiece u p) v r)
    (cuts : Cuts g p.time z x y z' x' y₀) (stamp : z'.okay p.time)
    (link : SimplePost z'.site g.size p Q) (added : Added y₀ y₁ (posting p Q)) :
    ∃ F, Exclusive g (z'.withPiece u p) F ∧
      freshArcs z'.site p (direct z E) (direct (z'.withPiece u p) F) y y₁ := by
  obtain ⟨G,w,R,q,t,d⟩ := a₀.stage cuts
  refine ⟨_,w.register b stamp link,fun u v => R u v ∨ posting p Q u v,
    q.join added (fun _ _ => Iff.rfl),?_,?_⟩
  · intro u v
    rw [direct_install stamp,t,or_assoc]
  intro u v m
  rcases m with l|l
  · exact (d _ _ l).imp Or.inr Or.inr
  cases y : p.src with
  | true =>
    simp only [posting,y,ite_true,Print.source] at l
    exact .inl (.inl (by rw [y]; exact l.1))
  | false =>
    simp only [posting,y,Bool.false_eq_true,ite_false,Print.sink] at l
    exact .inr (.inl (by rw [y]; exact l.2))

attribute [local irreducible] prepare deposit post

theorem run (h : Ready g z v r) (a : Piece.Valid z.site g.size p)
    (c : z.okay p.time) (x : Tickets) (y : Batch) :
    ∃ z' x' y' d F, enter (z.state v r x y,g.size,g.threshold,p) =
      (Rack.state z' v r x' y',d) ∧
      Ready g z' v r ∧ Admits g p z x y z' x' y' ∧
      Exclusive g z' F ∧ freshArcs z'.site p (direct z E) (direct z' F) y y' ∧
      d+due g z' x' y' ≤ due g z x y+tariff g z.site := by
  obtain ⟨f,k⟩ := token_spec z.site.board p
  obtain ⟨t,u,l,d,e,w,h',c',a',b⟩ := prepare_spec h c (a.tidy h.valid.graphic) x y
  have q := w.valid.mpr a
  rw [← w.board] at a'
  obtain ⟨m,d',Q,f',j,s,q'⟩ := post_unique h' q c'.1 u l
  obtain ⟨o,y',d'',j',n,z₀,q''⟩ :=
    deposit_spec (f:=ownerSet t p) h' q rfl a' u m
  have added : Added l y' (posting p Q) := s.join z₀ (by simp [mute])
  obtain ⟨F,ok,new⟩ := a₀.arcs n w c' j added
  refine ⟨_,_,_,(token (z.site.board,p)).2+(d+(d'+d''+1)+1)+1,F,?_,n,
    .add _ Q w c' j.joined added,ok,new,?_⟩
  · simp only [Piece.time] at e
    simp only [enter,Cost.bind,Cost.frame,Rack.state,Rack.vault,Session.pad,f] at e f' j' ⊢
    simp only [e,f',j']
  unfold due at b q'' ⊢
  unfold tariff
  unfold toll at q'
  rw [w.height] at q'
  rw [w.price] at q''
  omega

end Exclusive
end GMP.Search.Depot
