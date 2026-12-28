import GMP.Time.Search.MiniModels

/-!
# Selecting an unissued reservation or a due event
-/

namespace GMP.Search.Mini

open GMP.Cost GMP.Queries.Digit

namespace Local

def external (z : Input) := exclude (z.1.1,z.1.2.2.1,z.2.1)
def wanted (z : Input) : Run Choice :=
  let t := z.1.1
  let order := z.1.2.2.2.1
  Cost.bind (external z) fun r =>
  Cost.bind (mutualMask (t,r,order,order)) fun q =>
  Cost.bind (exclude (t,q,z.2.2.1)) fun a => pick (t,a)

def front (z : Input) : Run Choice :=
  let t := z.1.1
  let order := z.1.2.2.2.1
  Cost.bind (external z) fun r =>
  Cost.bind (both (t,r,z.2.2.2)) fun a =>
  Cost.bind (firstMask (t,a,order,order)) fun q => pick (t,q)

def date (z : Array ℕ × ℕ × ℕ) :=
  Cost.bind (Cost.read z.1 z.2.1 0) fun x =>
  Cost.bind (Cost.read z.1 z.2.2 0) fun y => Cost.add x y

theorem external_expr : Expr Bit external := by certify_cost [exclude_expr]
theorem wanted_expr : Expr Bit wanted := by
  certify_cost [external_expr,mutualMask_expr,exclude_expr,pick_expr]
theorem front_expr : Expr Bit front := by
  certify_cost [external_expr,both_expr,firstMask_expr,pick_expr]
theorem date_expr : Expr Bit date := by certify_cost

theorem external_cost (z : Input) : (external z).2 = 6 := rfl
theorem wanted_cost (z : Input) : (wanted z).2 = 71 := rfl
theorem front_cost (z : Input) : (front z).2 = 99 := rfl
theorem date_cost (z : Array ℕ × ℕ × ℕ) : (date z).2 = 5 := rfl

variable {b : System} {e : Control} {s : Phase} {m : Ledger}

theorem external_spec (g : b.Displays e) (h : s.Shows b.k m) :
    Represents b.k (external (e,m)).1 (s.pending b) :=
  g.valid.exclude g.edges h.partition

theorem wanted_spec (g : b.Displays e) (h : s.Shows b.k m) :
    Picks b.k (s.fresh b) (wanted (e,m)).1 :=
  g.valid.pick (g.valid.exclude (g.valid.mutualMask (external_spec g h) g.keys g.keys) h.issued)

theorem front_spec (g : b.Displays e) (h : s.Shows b.k m) :
    Picks b.k (s.first b) (front (e,m)).1 :=
  g.valid.pick (g.valid.firstMask (g.valid.both (external_spec g h) h.due) g.keys g.keys)

theorem date_spec (g : b.Displays e) {x y : ℕ} (p : b.edges x y) :
    date (e.2.1,x,y) = (b.date x y,5) := by
  obtain ⟨a,d⟩ := b.in_range p
  simp only [date,Cost.bind,Cost.read,g.stamp x a,g.stamp y d,Option.getD_some,
    Cost.add,System.date]

end Local

end GMP.Search.Mini

