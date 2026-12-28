import GMP.Time.Search.WireSwitch

/-!
# Attaching one terminal to a selected history row
-/

namespace GMP.Search.Wire.Print

open GMP.Cluster hiding Shape
open GMP.Cost GMP.Queries.Digit GMP.Search.Geometry

open GMP.Search.Indexing
open Atlas
attribute [local irreducible] roll slice bisect tag
variable {a : Site} {K N H i j d z t : ℕ} {k : TypeId} {y : Pattern} {u v : Pin} {q : Ink} {x : ℕ} {r w : Bool} {m : Canopy.Store}

abbrev Contact := Request × Sink × Bool × Bool
abbrev Address := Request × (ℕ × TypeId × ℕ) × Bool

def contact (x : Contact) : Run Lane :=
  let k := x.2.1
  Cost.bind (options (x.1,k.2.2)) fun u =>
  switch ((((x.1.1.2.2,x.1.2),x.2.2.1,k),x.2.2.2),u)

def admit (x : Address) : Run Lane :=
  let i := x.1.2
  let k := x.2.1
  Cost.bind (Canopy.row (x.1.1.1.2,i)) fun h =>
  Cost.bind (tag ((x.1.1.1.1,h.1),k.2.2)) fun z =>
  Cost.bind (post (true,k.1)) fun u =>
  Cost.bind (port ((x.1.1.2.2,i),x.2.2,k.2.1,z)) fun v =>
  emit (u,v)

theorem contact_expr : Expr Bit contact := by certify_cost [options_expr,switch_expr]
theorem admit_expr : Expr Bit admit := by
  certify_cost [Canopy.row_expr,tag_expr,post_expr,port_expr,emit_expr]

theorem switch_spec (b : Info) (h : Options a i q b) (x : ℕ) (y : Pattern) (w r : Bool) :
    Sends (switch ((board a i x w y q,r),b)).1 (channel a i x y w r q) := by
  cases z : b.1.1 with
  | true => exact h.ordinary_on z
  | false =>
    cases e : (r || b.1.2) with
    | true => exact h.muted z e
    | false => exact h.extra_on z e

theorem contact_spec (g : Given a N K H i m) (p : validInk N q)
    (x : ℕ) (y : Pattern) (w r : Bool) :
    let z := contact (request a m i,letter a x y q,w,r)
    Sends z.1 (channel a i x y w r q) ∧ z.2 ≤ 16566 := by
  obtain ⟨b,d,u,h,c⟩ := options_spec g p
  change options (request a m i,(letter a x y q).2.2) = _ at u
  dsimp only [contact,Cost.bind]
  rw [u]
  refine ⟨switch_spec b h x y w r,?_⟩
  change d + (switch ((board a i x w y q,r),b)).2 + 1 ≤ _
  have := switch_price a i x w r y q b
  omega

theorem admit_spec (g : Given a N K H i m) (x : ℕ) (k : TypeId) (f : ℕ) (w : Bool) :
    let z := admit (request a m i,(x,k,f),w)
    Sends z.1 (source x (· = a.terminalIn k i f w)) ∧ z.2 ≤ 132 := by
  have := (tag_price a.board (a.tree.data i).1 f).2
  simp only [admit,request,Cost.bind,g.records.row g.node.2,post_eq,port_eq,emit_eq]
  exact ⟨Sends.arc _ _ (fun _ _ => Iff.rfl),by omega⟩

end GMP.Search.Wire.Print

