import GMP.Near.Cascade.Directory.Lookup
import GMP.Near.Cascade.Direct

/-!
# The first searches of a fractional cascade

At each root we perform one binary search for each role and each
coordinate. The number of such searches is a function of the fixed
tuple arity alone.
-/

namespace GMP.Near.Cascade.Trace

open GMP.Cluster GMP.Cost GMP.Near.Fixed GMP.Near.Visit GMP.Near.Route GMP.Near.Codec
open GMP.Reduction.ArrayCode

abbrev Request := (Directory.Context × Directory.State) × Book × Marks

def Request.z (g : Request) := g.1.1
def Request.w (g : Request) := g.1.2
def Request.t (g : Request) := g.2.1
def Request.m (g : Request) := g.2.2

def stripe (k : ℕ) := 160 * Archive.width k

def root (k : ℕ) (g : Request) (i : ℕ) :=
  Directory.index (g.t.1+1) (i/Archive.width k)

def probe (k : ℕ) (g : Request) (i : ℕ) :=
  let j := i%Archive.width k
  Archive.probeAt k (g.z.y.s,g.m,j)

def target (k : ℕ) (v : Request × ℕ) := probe k v.1 v.2

def goal (k : ℕ) (v : Request × ℕ) : Binary.Goal :=
  let g := v.1
  (target k v,(Directory.span g.1.2.2 (root k g v.2)).2,height g.1.1.x)

def read (k : ℕ) (v : (Request × ℕ) × ℕ) :=
  let r := root k v.1.1 v.1.2
  Directory.read ((v.1.1.w,r),v.2)

section Syntax
variable {F : Type} [Field F] [DecidableEq F]

def probeFormula (k : ℕ) : Formula F (target k) := by
  fixed_formula [Archive.probeFormula (F := F) k]

def goalFormula (k : ℕ) : Formula F (goal k) := by
  fixed_formula [probeFormula (F := F) k]

def readFormula (k : ℕ) : Formula F (read k) := by
  fixed_formula [Directory.readFormula (F := F)]

variable (F) in
def roots (k : ℕ) :=
  Binary.batch (stripe k) (goalFormula (F := F) k) (readFormula k)

theorem checkedRoots (k : ℕ) : Checked F (fun x => keep x (roots F k x)) :=
  Binary.checkedBatch _ (goalFormula k) (readFormula k)

end Syntax

structure Ready (k R K : ℕ) (g : Request) : Prop where
  base : Directory.Ready g.z R K
  progress : Directory.Progress g.z K g.z.L g.w
  first : Visit.Index g.z.x R (arity k) g.t
  ranks : ∀ i < arity k, Valid g.z.y.N (atRank g.m i)
  enough : Enough g.z.x K
  fit : g.z.x.H ≤ g.z.x.D^36

def Roots (k : ℕ) (g : Request) (a : Array ℕ) :=
  ∀ i < stripe k, Directory.Found g.w (root k g i) (probe k g i) (load a i)

variable {k R K i j : ℕ} {g : Request}

theorem stripe_pos (k : ℕ) : 0 < stripe k := Nat.mul_pos (by decide) (Archive.width_pos k)

theorem role_lt (hi : i < stripe k) : i/Archive.width k < 160 :=
  Archive.idiv hi (Archive.width_pos k)

theorem Ready.goal (a : Ready k R K g) (hi : i < stripe k) :
    Binary.Valid (goal k) (read k) g (height g.z.x) i := by
  have live : Directory.live g.z (root k g i) := by
    rw [Directory.live,root,Directory.index_slot _ (role_lt hi)]
    exact a.base.tree.tree.reg.root_live a.first.owner
  have good := a.progress.complete _ (a.base.finish.mpr live)
  simp only [Binary.Valid,Trace.goal,read,Directory.read]
  exact ⟨good.1.sorted,good.length.trans_lt a.enough,le_rfl⟩

theorem roots_spec (F : Type) [Field F] [DecidableEq F] (k : ℕ) :
    ∃ C : ℕ, ∀ R K g, Ready k R K g →
      let y := roots F k g
      Roots k g y.1 ∧ y.2 ≤ C*(g.z.x.H+1) := by
  obtain ⟨A,search⟩ := Binary.batch_spec (stripe k) (goalFormula (F := F) k) (readFormula k)
  refine ⟨11*A,?_⟩
  intro R K g h
  obtain ⟨found,cost⟩ := search g _ (fun _ hi => h.goal hi)
  refine ⟨found,cost.trans ?_⟩
  rw [Nat.mul_comm 11,Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  unfold height
  omega

end GMP.Near.Cascade.Trace
