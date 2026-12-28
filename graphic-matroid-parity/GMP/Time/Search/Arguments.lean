import GMP.Time.Search.Scalars

/-!
# Arguments passed to the two mutation routines

For Grow, the mate bit is evaluated against the old dictionary
before allocating a pivot pair. For Join the old root comparison
settles whether the interpreter must stop.
-/

namespace GMP.Search.Change.Core

open GMP.Cost GMP.Graphic UMP.HI Names Ordered.Input Climb

def partner (y : ℕ) : Run ℕ :=
  Cost.bind (Cost.mod y 2) fun r =>
  branch (Cost.eq r 0) (fun _ => Cost.sub y 1) (fun _ => Cost.add y 1)

def growArgs (u : LowerIndex) : Run (Call × ℕ × Bool) :=
  Cost.bind (growEnds u) fun p =>
  Cost.bind (partner p.2) fun v =>
  Cost.bind (adjacent (u.1.2,p.1,v)) fun hit =>
  ret (((u.1.2.base,u.1.2.used,u.1.1),p),v,hit)

def joinArgs (u : UpperIndex) : Run (Call × Bool) :=
  Cost.bind (joinEnds u) fun p =>
  Cost.bind (common (u.1.2,p)) fun same =>
  ret (((u.1.2.base,u.1.2.used,u.1.1),p),same)

theorem partner_checked : Expr Bit partner := by certify_cost
theorem growArgs_checked : Expr Bit growArgs := by
  certify_cost [growEnds_checked,partner_checked,adjacent_checked]
theorem joinArgs_checked : Expr Bit joinArgs := by certify_cost [joinEnds_checked,common_checked]

theorem partner_cost (y : ℕ) : (partner y).2 = 5 := by
  by_cases h : y % 2 = 0 <;>
    simp [partner,Cost.bind,Cost.mod,branch,Cost.eq,Cost.sub,Cost.add,h]

theorem growArgs_cost (s : LowerIndex) : (growArgs s).2 ≤ 189 := by
  have one := growEnds_cost s
  have two := adjacent_cost s.1.2 (growEnds s).1.1 (partner (growEnds s).1.2).1
  simp only [growArgs,Cost.bind,ret,partner_cost]
  omega

theorem joinArgs_cost (s : UpperIndex) : (joinArgs s).2 ≤ 35 := by
  have one := joinEnds_cost s
  simp only [joinArgs,Cost.bind,ret,common,Cost.read,Cost.eq]
  omega

variable {n m k h i j : ℕ} {x y : Node n m} {t : State (Node n m) Bit}
  {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {fn : Node n m → Physical.Code (Node n m)} {q : Core}
  {A : UMP.PairMatrix Bit n m}

theorem partner_val (real : (config A s).real y = true) :
    (partner (num y)).1 = num ((config A s).mate y) := by
  rcases y with ⟨i,b⟩|z
  · cases b
    · change (partner (2*i.val+1)).1 = 2*i.val+1+1
      have e : (2*i.val+1)%2 ≠ 0 := by omega
      simp only [partner,Cost.bind,Cost.mod,branch,Cost.eq,Cost.add,decide_eq_true_eq,e,ite_false]
    change (partner (2*i.val+1+1)).1 = 2*i.val+1
    have e : (2*i.val+1+1)%2 = 0 := by omega
    simp only [partner,Cost.bind,Cost.mod,branch,Cost.eq,Cost.sub,decide_eq_true_eq,e,ite_true,
      Nat.add_sub_cancel]
  cases z <;> contradiction

namespace Ready

variable (a : q.Ready G s t fn)
include a

theorem discover (p : t.vl.read k i = some x) (r : (config G.matrix s).input[j]? = some y)
    (u : (machine G.matrix s).unseen t y = true) (hit : (machine G.matrix s).edge t x y = true) :
    Physical.Discovery (config G.matrix s) t k x y :=
  Physical.Discovery.of_scan a.core (a.directory.ok.2.1.space (bank _ _)) p r u hit

theorem growArgs_val (hs : UMP.Independent G.matrix s)
    (p : t.vl.read k i = some x) (r : (config G.matrix s).input[j]? = some y)
    (u : (machine G.matrix s).unseen t y = true) (hit : (machine G.matrix s).edge t x y = true) :
    (growArgs ((k,q),i,j)).1 =
      (call t k x y,num ((config G.matrix s).mate y),
        (machine G.matrix s).edge t x ((config G.matrix s).mate y)) := by
  have pair := partner_val (a.discover p r u hit).real
  have eq := a.adjacent_val hs (a.virgin p r u).2
  simp only [growArgs,Cost.bind,a.growEnds_eq,p,r,Option.map_some,Option.getD_some,
    pair,eq,ret,base,used,a.header]
  rfl

theorem joinArgs_val (p : t.vl.read h i = some x) (r : t.vl.read (2*k+1-h) j = some y) :
    (joinArgs ((k,q),h,i,j)).1 = (call t k x y,(machine G.matrix s).sameRoot t x y) := by
  have eq := Bool.eq_iff_iff.mpr
    (a.common_val (a.core.ord.slots _ _ _ p).1 (a.core.ord.slots _ _ _ r).1)
  simp only [joinArgs,Cost.bind,a.joinEnds_eq,p,r,Option.map_some,Option.getD_some,
    eq,ret,base,used,a.header]
  rfl

end Ready
end GMP.Search.Change.Core
