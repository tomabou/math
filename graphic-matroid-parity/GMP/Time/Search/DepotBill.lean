import GMP.Time.Search.DepotBrood

/-!
# Physical output and amortized price of splitting a heavy leaf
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
variable {a : Site} {K N H i j d t : ℕ} {g : Rates} {z z' : Rack} {w : Canopy.Plan} {k : TypeId} {y : Pattern}  {q : Ink} {x : Tickets} {y' : Batch}  {m : Canopy.Store} {b : Site} {idx : VEB.Index} {c f n : ℕ} {p l : Piece} {v : Mini.Kit} {r : Vectors.Array2} {L : List Piece} {u : Rows} {o : Parcel.Directory} {T : ℕ}

attribute [local irreducible] divide Session.update brood

theorem force_spec (h : Ready g z v r) (l : z.site.tree.leaf i)
    (m : g.threshold ≤ (z.tokens i).length) (t : z.okay c) (x : Tickets) (y : Batch) :
    ∃ w m idx y' d, force (unpacked z v r x y i g.size c) =
      ((settled z i w m idx).state v r (copied z i w x) y',d) ∧ Cut g z i w ∧
      w.2.1 = c ∧ Ready g (settled z i w m idx) v r ∧ Added y y' (extra z i w) ∧
      d+y'.size+(copied z i w x).size ≤ y.size+x.size+bill g z.site := by
  obtain ⟨w,c₁,e₁,z₁,r',b₁⟩ := divide_spec h l m t
  obtain ⟨m',idx',a,c₂,e₂,z₂,w₂,b₂⟩ := h.update (w':=w) l z₁.balance z₁.now.1 y
  obtain ⟨b,d,e₃,w₃,b₃⟩ := z₁.traverse h z₂ x a
  refine ⟨w,m',idx',b,c₁+(c₂+(d+0+1)+1)+1,?_,z₁,r',z₁.ready h z₂,
    w₂.join w₃ (fun _ _ => Iff.rfl),?_⟩
  · simp only [Rack.vault,Session.pad] at e₁ e₂
    simp only [Locker.work,cabinet] at e₃
    simp only [force,unpacked,settled,Rack.withRows,Rack.state,Rack.vault,Rack.branch,
      Session.pad,data,Rack.tokens,Cost.bind,Cost.frame,ret] at e₁ ⊢
    simp only [e₁,e₂,e₃]
  have := z₁.cost
  omega

def credit (g : Rates) (z : Rack) := tax g.threshold z.rows * rate g z.site

theorem Cut.funded (h₀ : Cut g z i w) (h : Ready g z v r) (m : Canopy.Store) (b : VEB.Index) :
    bill g z.site + credit g (settled z i w m b) ≤ credit g z := by
  have a := Nat.mul_le_mul_right (rate g z.site) (h₀.release h)
  have t := h.enough
  have e := bill_le (g:=g) (by omega) z.site
  rw [Nat.add_mul] at a
  change bill g z.site + tax g.threshold (expanded z i w) * rate g z.site ≤ _
  unfold credit
  omega

end GMP.Search.Depot

