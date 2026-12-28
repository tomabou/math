import GMP.Near.Cascade.TransferProof

/-!
# A book of local anchors for every nonempty visit

The answers are kept in one contiguous table. A book points into
this table at the start of its own range.
-/

namespace GMP.Near.Cascade.Trace

open GMP.Cluster GMP.Cost GMP.Near.Fixed GMP.Near.Visit GMP.Near.Route GMP.Near.Codec
open GMP.Reduction.ArrayCode

def locate (k : ℕ) (v : Tape × ℕ) :=
  let g := v.1.1
  let j := v.2/stripe k
  let i := v.2%stripe k
  let u := host k (g,j)
  if u = 0 then 0 else
  let r := Directory.index u (i/Archive.width k)
  let p := load v.1.2 v.2
  Directory.value (g.1.1,g.1.2,r,p)

def offset (k j l : ℕ) := j*stripe k+l*Archive.width k

def book (k : ℕ) (g : Request) (a : Array ℕ) (j l : ℕ) : Book :=
  (Directory.index (host k (g,j)) l,g.m,offset k j l,a)

def Located (k : ℕ) (g : Request) (a : Array ℕ) :=
  ∀ j < steps (arity k) g.z.x.H, host k (g,j) ≠ 0 → ∀ l < 160,
    Visit.Index g.z.y g.z.M (arity k) (book k g a j l)

section Syntax
variable {F : Type} [Field F] [DecidableEq F]

def locateFormula (k : ℕ) : Formula F (locate k) := by
  fixed_formula [hostFormula (F := F) k,Directory.valueFormula (F := F)]

variable (F) in
def locations (k : ℕ) :=
  table (lengthFormula (F := F) k) (locateFormula k) 0

theorem checkedLocations (k : ℕ) : Checked F (fun x => keep x (locations F k x)) :=
  checkedTable (lengthFormula k) (locateFormula k) 0

end Syntax

variable {k R K i j l : ℕ} {g : Request} {a w : Array ℕ}

theorem Ready.anchor (h : Ready k R K g) (done : Done k g w)
    (out : Exact (count k g) (fun n => locate k ((g,w),n)) a)
    (hj : j < steps (arity k) g.z.x.H) (pos : host k (g,j) ≠ 0)
    (hi : i < stripe k) :
    Virtual.Anchor g.z.y.s g.z.y.a (owner k g j i) (probe k g i) (load a (j*stripe k+i)) := by
  have hn : j*stripe k+i < count k g := pack_lt hj hi
  have found := done _ hn
  simp only [Hit,pair_div _ hi,pair_mod _ hi] at found
  have key := Archive.key_valid h.base.second.link.reg.tree h.ranks
    (Archive.imod i (Archive.width_pos k))
  simp only [load,out.cell _ hn,Option.getD_some,locate,pair_div _ hi,pair_mod _ hi,
    ite_eq_right pos]
  exact (found pos).local h.base h.progress (h.live hi hj pos) key

theorem Ready.located (h : Ready k R K g) (done : Done k g w)
    (out : Exact (count k g) (fun n => locate k ((g,w),n)) a) : Located k g a := by
  intro j hj pos l hl
  have alive : Directory.live g.z (Directory.index (host k (g,j)) l) := by
    rw [Directory.live,Directory.index_slot _ hl]
    exact (h.first.tower_live h.base.tree h.fit hj pos).1.1.1
  refine ⟨arity_pos _,alive.bound,h.ranks,?_⟩
  intro i hi
  have small : i < Archive.width k := hi
  have key := h.anchor done out hj pos (show l*Archive.width k+i < stripe k from pack_lt hl small)
  simp only [owner,pair_div _ small,probe,pair_mod _ small] at key
  simp only [book,answer,offset,Nat.add_assoc]
  exact key

theorem locations_spec (F : Type) [Field F] [DecidableEq F] (k : ℕ) :
    ∃ C : ℕ, ∀ R K g w, Ready k R K g → Done k g w →
      let y := locations F k (g,w)
      Located k g y.1 ∧ y.2 ≤ C*(g.z.x.H+1) := by
  obtain ⟨A,all⟩ := table_spec (lengthFormula (F := F) k) (locateFormula k) 0
  refine ⟨A*(arity k*stripe k+1),?_⟩
  intro R K g w h done
  obtain ⟨yes,cost⟩ := all (g,w)
  refine ⟨h.located done yes,cost.trans ?_⟩
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (work k _)

end GMP.Near.Cascade.Trace
