import GMP.Time.Search.LockerRead

/-!
# Testing whether the current nonsingleton row holds the terminal
-/

namespace GMP.Search.Wire.Locker

open GMP.Cluster hiding Shape
open GMP.Cost GMP.Queries.Digit GMP.Search.Geometry

open Piece
open Atlas
attribute [local irreducible] roll slice bisect tag
variable {a : Site} {K N H i j d z t : ℕ} {k : TypeId} {y : Pattern}  {q : Ink} {x : ℕ}  {m : Canopy.Store} {b : VEB.Index} {c f n : ℕ} {p l : Piece} {v : Mini.Kit} {r : Vectors.Array2} {L : List Piece}

abbrev Decision := (Bool × Bool) × Shape × Four

def inspect (z : Print.Request × Piece) : Run Decision :=
  let s := z.1.1.1.1
  let m := z.1.1.1.2
  let i := z.1.2
  Cost.bind (Canopy.row (m,i)) fun r =>
  Cost.bind (Parcel.checkLarge (s,r.1)) fun u =>
  Cost.bind (token (s,z.2)) fun f =>
  Cost.bind (Atlas.read (((m,s),f),i)) fun d =>
  Cost.bind (Cost.lt 0 d.1) fun n =>
  Cost.bind (Cost.conj u n) fun l => ret ((l,n),r.1,f)

theorem inspect_expr : Expr Bit inspect := by
  certify_cost [Canopy.row_expr,Parcel.checkLarge_expr,token_expr,Atlas.read_expr]

theorem score_pos (n : a.tree.node i) (p : Piece) :
    0 < (score a.board a.tree (p.tokens a.board) i).1 ↔ seen a i p := by
  refine ⟨?_,fun x => (score_bounds n x).1⟩
  intro v
  by_contra x
  have b : ∀ t < 4, item (flags a.board a.tree (p.tokens a.board) i) t = 0 := by
    intro t d
    have := binary a.board a.tree (p.tokens a.board) i t
    have y : item (flags a.board a.tree (p.tokens a.board) i) t ≠ 1 :=
      fun w => x ⟨t,d,tested.mp w⟩
    omega
  rw [score_eq _ _ n] at v
  have l := b 0 (by decide)
  have r := b 1 (by decide)
  have u := b 2 (by decide)
  have v' := b 3 (by decide)
  simp [item] at l r u v'
  simp [total,l,r,u,v'] at v

theorem inspect_spec (g : Print.Given a N K H i m) (p : Piece) :
    ∃ l n d, inspect (Print.request a m i,p) = (((l,n),a.place i,p.tokens a.board),d) ∧
      (l = true ↔ stays a i p) ∧ (n = true ↔ seen a i p) ∧ d ≤ 138 := by
  obtain ⟨u,h⟩ := Parcel.checkLarge_spec g.valid.layout (g.valid.tiling.valid _ g.node)
  obtain ⟨f,b⟩ := token_spec a.board p
  obtain ⟨t,e,c⟩ := Atlas.read_spec g.records g.node a.board (p.tokens a.board)
  let y := (0 < (score a.board a.tree (p.tokens a.board) i).1)
  let l := (Parcel.checkLarge (a.board,a.place i)).1
  refine ⟨l && decide y,decide y,1+(14+((token (a.board,p)).2+(t+(1+(1+0+1)+1)+1)+1)+1)+1,?_,
    ?_,decide_eq_true_iff.trans (score_pos g.node p),by omega⟩
  · simp only [inspect,Print.request,Cost.bind,g.records.row g.node.2,f,e,Cost.lt,Cost.conj,ret]
    change (Parcel.checkLarge (a.board,(a.tree.data i).1)).2 = 14 at h
    rw [h]
    rfl
  rw [Bool.and_eq_true]
  exact and_congr u (decide_eq_true_iff.trans (score_pos g.node p))

end GMP.Search.Wire.Locker

