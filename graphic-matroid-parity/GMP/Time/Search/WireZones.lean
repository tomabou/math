import GMP.Time.Search.WireRelease

/-!
# Producing a sink arc from a segment or one branch slot
-/

namespace GMP.Search.Wire.Print

open GMP.Cluster hiding Shape
open GMP.Cost GMP.Queries.Digit GMP.Search.Geometry

open GMP.Search.Indexing
open Atlas
attribute [local irreducible] roll slice bisect tag
variable {a : Site} {K N H i j d z t : ℕ} {k : TypeId} {y : Pattern} {u v : Pin} {q : Ink} {x : ℕ} {r w : Bool} {m : Canopy.Store}

open Cliff
attribute [local irreducible] beam contact

abbrev ZoneEnv := Source × Sink
abbrev Panel := ZoneEnv × Zone

def env (a : Site) (m : Canopy.Store) (x : ℕ) (y : Pattern) (q : Ink) : ZoneEnv :=
  (((a.board,m),a.film),letter a x y q)

def via (z : Panel) : Run Lane :=
  let r := z.1.1
  let t := z.1.2
  let i := z.2.2
  Cost.bind (read (r.1.2,i)) fun s =>
  Cost.bind (beam ((r.1.1,s.2.2),t.2.2.1)) fun b =>
  Cost.bind (span ((r.2.2,i.1),i.2,t.2.1,b)) fun u => deliver (u,t.1)

def arm (z : Panel × ℕ) : Run Lane :=
  let v := z.1.1
  Cost.bind (Canopy.row (v.1.1.2,z.1.2.2.1)) fun t =>
  Cost.bind (Cost.add t.2.2.2 z.2) fun i =>
  contact ((v.1,i),v.2,true,true)

def fire (z : Panel × ℕ) : Run Lane :=
  Cost.branch (ret z.1.2.1) (fun _ => arm z) fun _ =>
  Cost.branch (Cost.eq z.2 0) (fun _ => via z.1) (fun _ => cleared 0)

theorem via_expr : Expr Bit via := by
  certify_cost [read_expr,beam_expr,span_expr,deliver_expr]

theorem arm_expr : Expr Bit arm := by
  certify_cost [Canopy.row_expr,contact_expr]

theorem fire_expr : Expr Bit fire := by
  certify_cost [arm_expr,via_expr,cleared_expr]

def zones : Press Panel := ⟨fire,fire_expr⟩

theorem via_spec (g : Given a N K H i m) (z : a.room i d)
    (_u x : ℕ) (y : Pattern) (q : Ink) :
    let v := via (env a m x y q,false,i,d)
    Sends v.1 (sink x (a.openOut q y (false,i,d))) ∧ v.2 ≤ 16410 := by
  have b := (beam_price g.valid.layout.toLayout g.valid.graphic (g.valid.can_see g.node z) q).2
  simp only [via,env,letter,Cost.bind,g.read z.1,info,span_eq,deliver_eq]
  exact ⟨Sends.arc _ _ (fun _ _ => Iff.rfl),by omega⟩

theorem arm_spec (g : Given a N K H i m) (z : 0 < a.tree.base i)
    (h : j < 5) (p : validInk N q) (x d : ℕ) (y : Pattern) :
    let v := arm ((env a m x y q,true,i,d),j)
    Sends v.1 (channel a (a.tree.base i+j) x y true true q) ∧ v.2 ≤ 16570 := by
  have n := (g.valid.tiling.proper.child g.node z h).1
  have r := contact_spec {g with node := n} p x y true true
  unfold arm env
  dsimp only
  simp only [Cost.bind,g.records.row g.node.2,Cost.add]
  refine ⟨r.1,?_⟩
  have c := r.2
  unfold request Canopy.Tree.base at c
  omega

end GMP.Search.Wire.Print

