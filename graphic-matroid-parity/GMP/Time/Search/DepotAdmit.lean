import GMP.Time.Search.DepotPost

/-!
# Amortized attachment of a point or a path at one site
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
variable {a : Site} {K N H i j d t : ℕ} {g : Rates} {z z' : Rack} {w : Canopy.Plan} {k : TypeId} {y : Pattern}  {q : Ink} {x : Tickets} {y' : Batch}  {m : Canopy.Store} {b : Site} {idx : VEB.Index} {c n : ℕ} {f : Four} {p l : Piece} {v : Mini.Kit} {r : Vectors.Array2} {L : List Piece} {u : Rows} {o : Parcel.Directory} {T : ℕ}

abbrev Insertion := Active × ℕ × ℕ × Piece

def enter (z : Insertion) : Run Active :=
  let p := z.2.2.2
  Cost.bind (token (z.1.1.1.1.1,p)) fun f =>
  Cost.bind (Cost.frame prepare (p,z.1,z.2.1,z.2.2.1,p.1.2.2.2,f)) fun w =>
  Cost.bind (Cost.frame post (w.1,w.2,w.1)) fun b => deposit (b.2.1,b.1,b.2.2)

theorem enter_checked : Checked Bit enter := by
  certify_cost [token_expr,prepare_checked,post_checked,deposit_checked]

def tariff (g : Rates) (a : Site) :=
  1469198+1400000*a.height+1208*VEB.layers g.size+96*rate g a

inductive Admits (g : Rates) (p : Piece) (z : Rack) (x : Tickets) (y : Batch) :
    Rack → Tickets → Batch → Prop where
  | add {t : Rack} {l : Tickets} {u w : Batch} (rows : Rows) (E : Pin → Prop) :
      Cuts g p.time z x y t l u → t.okay p.time → Joined t.site g.size p E →
      Added u w (posting p E) →
      Admits g p z x y (t.withPiece rows p) (draft t p (ownerSet t p) l 4) w

namespace Cuts
variable {x' : Tickets} {y₀ y₁ : Batch} (h : Cuts g c z x y₀ z' x' y₁)
include h

theorem height : z'.site.height = z.site.height := by induction h <;> first | rfl | assumption
theorem base : z'.site.base = z.site.base := by unfold Site.base; rw [h.film]

theorem price : rate g z'.site = rate g z.site := by
  unfold rate bill
  rw [h.base,h.height]
end Cuts

attribute [local irreducible] prepare deposit post

theorem enter_spec (h : Ready g z v r) (a : Piece.Valid z.site g.size p)
    (c : z.okay p.time) (x : Tickets) (y : Batch) :
    ∃ z' x' y' d, enter (z.state v r x y,g.size,g.threshold,p) =
      (Rack.state z' v r x' y',d) ∧
      Ready g z' v r ∧ Admits g p z x y z' x' y' ∧
      d+due g z' x' y' ≤ due g z x y+tariff g z.site := by
  obtain ⟨f,k⟩ := token_spec z.site.board p
  obtain ⟨t,u,l,d,e,w,h',c',a',b⟩ := prepare_spec h c (a.tidy h.valid.graphic) x y
  have q := w.valid.mpr a
  rw [← w.board] at a'
  obtain ⟨m,d',E,f',j,s,q'⟩ := post_spec h' q c'.1 u l
  obtain ⟨o,y',d'',j',n,z₀,q''⟩ :=
    deposit_spec (f:=ownerSet t p) h' q rfl a' u m
  refine ⟨_,_,_,(token (z.site.board,p)).2+(d+(d'+d''+1)+1)+1,?_,n,
    .add _ E w c' j (s.join z₀ (by simp [mute])),?_⟩
  · simp only [Piece.time] at e
    simp only [enter,Cost.bind,Cost.frame,Rack.state,Rack.vault,Session.pad,f] at e f' j' ⊢
    simp only [e,f',j']
  unfold due at b q'' ⊢
  unfold tariff
  unfold toll at q'
  rw [w.height] at q'
  rw [w.price] at q''
  omega

end GMP.Search.Depot

