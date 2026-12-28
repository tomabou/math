import GMP.Near.Cascade.Roots
import GMP.Near.Fixed.Series

/-!
# Top-down transfer of predecessor counts

Copies of a stripe are consecutive in the array. Every noninitial
stripe reads its predecessor at exactly the same role and key number.
The transfer uses just one correction comparison.
-/

namespace GMP.Near.Cascade.Trace

open GMP.Cluster GMP.Cost GMP.Near.Fixed GMP.Near.Visit GMP.Near.Route GMP.Near.Codec
open GMP.Reduction.ArrayCode

abbrev Tape := Request × Array ℕ

def count (k : ℕ) (g : Request) := steps (arity k) g.z.x.H * stripe k

def host (k : ℕ) (v : Request × ℕ) :=
  Visit.tower (arity k) (v.1.1.1.x,v.1.2.1,v.2)

def owner (k : ℕ) (g : Request) (j i : ℕ) :=
  Directory.index (host k (g,j)) (i/Archive.width k)

def transfer (k : ℕ) (v : Tape × ℕ × Array ℕ) :=
  let g := v.1.1
  let x := g.1.1.x
  let j := v.2.1/stripe k
  let i := v.2.1%stripe k
  let u := host k (g,j)
  if u = 0 then 0 else
  if j%(x.H+1) = 0 then load v.1.2 i else
  let l := i/Archive.width k
  let m := x.par u
  let a := Directory.index m l
  let b := Directory.index u l
  let q := target k (g,i)
  let p := load v.2.2 ((j-1)*stripe k+i)
  let d := Virtual.side x.s x.a m u
  Directory.next (g.1.2,a,b,q,p,d)

section Syntax
variable {F : Type} [Field F] [DecidableEq F]

def lengthFormula (k : ℕ) : Formula F (fun v : Tape => count k v.1) := by
  change Formula F (fun v : Tape => steps (arity k) v.1.1.1.x.H * stripe k)
  fixed_formula

def hostFormula (k : ℕ) : Formula F (host k) := by
  fixed_formula [Visit.towerFormula (F := F) (arity k)]

def transferFormula (k : ℕ) : Formula F (transfer k) := by
  fixed_formula [hostFormula (F := F) k,probeFormula (F := F) k,Directory.nextFormula (F := F)]

variable (F) in
def transfers (k : ℕ) :=
  series (lengthFormula (F := F) k) (transferFormula k)

theorem checkedTransfers (k : ℕ) : Checked F (fun x => keep x (transfers F k x)) :=
  checkedSeries (lengthFormula k) (transferFormula k)

end Syntax

def Hit (k : ℕ) (g : Request) (n p : ℕ) :=
  let j := n/stripe k
  let i := n%stripe k
  host k (g,j) ≠ 0 → Directory.Found g.w (owner k g j i) (probe k g i) p

def Done (k : ℕ) (g : Request) (a : Array ℕ) :=
  ∀ n < count k g, Hit k g n (load a n)

variable {k R K i j n : ℕ} {g : Request} {a w : Array ℕ}

theorem Ready.live (h : Ready k R K g) (hi : i < stripe k) (hj : j < steps (arity k) g.z.x.H)
    (pos : host k (g,j) ≠ 0) :
    Directory.live g.z (owner k g j i) := by
  rw [Directory.live,owner,Directory.index_slot _ (role_lt hi)]
  exact (h.first.tower_live h.base.tree h.fit hj pos).1.1.1

theorem Ready.root_eq (h : Ready k R K g) (hj : j < steps (arity k) g.z.x.H)
    (pos : host k (g,j) ≠ 0) (zero : j%(g.z.x.H+1) = 0) :
    host k (g,j) = g.t.1+1 := by
  obtain ⟨⟨⟨live,own⟩,_⟩,dep⟩ := h.first.tower_live h.base.tree h.fit hj pos
  have eq := (h.base.tree.tree.depth_root live).mp (dep.trans zero)
  have item := h.base.tree.tree.reg.root _ h.first.owner
  exact h.base.tree.tree.reg.unique live (h.base.tree.tree.reg.root_live h.first.owner)
    (own.trans (congrArg Prod.fst item).symm) (eq.trans (congrArg Prod.snd item).symm)

theorem Ready.child_eq (h : Ready k R K g) (hi : i < stripe k)
    (child : Virtual.Child g.z.x.a g.z.x.z (host k (g,j-1)) (host k (g,j))) :
    Directory.child g.z (owner k g (j-1) i)
      (Virtual.side g.z.x.s g.z.x.a (host k (g,j-1)) (host k (g,j))) =
        owner k g j i := by
  unfold Directory.child owner
  rw [Directory.index_slot _ (role_lt hi),Directory.index_role _ (role_lt hi)]
  exact congrArg (fun u => Directory.index u (i/Archive.width k))
    (h.base.tree.tree.child_id ⟨child,rfl⟩)

end GMP.Near.Cascade.Trace
