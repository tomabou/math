import GMP.Near.Archive.Probes
import GMP.Near.Cascade.BinaryBatch

/-!
# Direct access to a first-coordinate catalog

The first owner is known when the query starts. All pairwise mark
lookups there use binary search, with no dependence on the number
of rows in the source.
-/

namespace GMP.Near.Cascade

open GMP.Cluster GMP.Cost GMP.Near.Fixed GMP.Near.Visit GMP.Near.Route GMP.Near.Codec
open GMP.Reduction.ArrayCode

def height (x : Frame) := x.H+10

def Enough (x : Frame) (K : ℕ) :=
  (2*K+2)*(x.H+1) < 2^(height x)

abbrev Direct := (Frame × Atlas) × ℕ × Marks
abbrev Found := Direct × Array ℕ

def directGoal (k : ℕ) (z : Direct × ℕ) : Binary.Goal :=
  let x := z.1.1.1
  (Archive.probeAt k (x.s,z.1.2.2,z.2),length z.1.1.2 z.1.2.1,height x)

def directKey (z : (Direct × ℕ) × ℕ) :=
  queryKey (z.1.1.1.1,z.1.1.1.2,z.1.1.2.1,z.2)

def extract (z : Found × ℕ) :=
  let p := load z.1.2 z.2
  queryReport (z.1.1.1.1,z.1.1.1.2,z.1.1.2.1,p)

def directBook (x : Direct) (a : Array ℕ) : Book := (x.2.1,x.2.2,0,a)

section Syntax
variable {F : Type} [Field F] [DecidableEq F]

def goalFormula (k : ℕ) : Formula F (directGoal k) := by
  fixed_formula [Archive.probeFormula (F := F) k]

def directKeyFormula : Formula F directKey := by fixed_formula [keyFormula (F := F)]

def extractFormula : Formula F extract := by fixed_formula [reportFormula (F := F)]

def fixedCount {X : Type} (n : ℕ) : Formula F (fun _ : X => n) :=
  .pure .index (.lit .index n)

variable (F) in
def direct (k : ℕ) :=
  Fixed.pass (Binary.batch (Archive.width k) (goalFormula (F := F) k) directKeyFormula)
    (table (fixedCount (F := F) (Archive.width k)) extractFormula 0)

theorem checkedDirect (k : ℕ) : Checked F (fun x => keep x (direct F k x)) :=
  checkedPass (Binary.checkedBatch _ (goalFormula k) directKeyFormula)
    (checkedTable (fixedCount _) extractFormula 0)

end Syntax

structure ValidDirect (k R K : ℕ) (z : Direct) : Prop where
  atlas : Ordered z.1.1 R K z.1.2
  enough : Enough z.1.1 K
  owner : z.2.1 < R
  ranks : ∀ i < arity k, Valid z.1.1.N (atRank z.2.2 i)

variable {k R K i : ℕ} {z : Direct} {a t : Array ℕ}

theorem ValidDirect.request (h : ValidDirect k R K z) (i : ℕ) :
    Binary.Valid (directGoal k) directKey z (height z.1.1) i := by
  simp only [Binary.Valid,directGoal,directKey,queryKey]
  have le := h.atlas.short h.owner
  have high : 2*K+2 ≤ (2*K+2)*(z.1.1.H+1) := by rw [Nat.mul_succ]; omega
  exact ⟨h.atlas.monotone h.owner,(le.trans high).trans_lt h.enough,le_rfl⟩

theorem ValidDirect.found (h : ValidDirect k R K z)
    (record : ∀ j < Archive.width k, Binary.Hit (directGoal k) directKey z j (load a j))
    (out : Exact (Archive.width k) (fun j => extract ((z,a),j)) t) :
    Index z.1.1 R (arity k) (directBook z t) := by
  refine ⟨arity_pos _,h.owner,h.ranks,?_⟩
  intro j hj
  have key := Archive.key_valid h.atlas.link.reg.tree h.ranks (show j < Archive.width k from hj)
  simp only [directBook,answer,Nat.zero_add,out.cell j hj,Option.getD_some]
  exact h.atlas.report h.owner (record _ hj) key

theorem direct_spec (F : Type) [Field F] [DecidableEq F] (k : ℕ) :
    ∃ C : ℕ, ∀ R K z, ValidDirect k R K z →
      let y := direct F k z
      Index z.1.1 R (arity k) (directBook z y.1) ∧ y.2 ≤ C*(z.1.1.H+1) := by
  obtain ⟨A,probe⟩ := Binary.batch_spec (Archive.width k) (goalFormula (F := F) k) directKeyFormula
  obtain ⟨B,report⟩ := table_spec (fixedCount (F := F) (Archive.width k)) extractFormula 0
  refine ⟨11*A+B*(Archive.width k+1)+1,?_⟩
  intro R K z h
  obtain ⟨found,cost⟩ := probe z _ (fun i _ => h.request i)
  let a := (Binary.batch (Archive.width k) (goalFormula (F := F) k) directKeyFormula z).1
  obtain ⟨built,work⟩ := report (z,a)
  simp only [direct,Fixed.pass,Cost.bind]
  refine ⟨h.found found built,?_⟩
  have le : A*(height z.1.1+1) ≤ 11*A*(z.1.1.H+1) := by
    rw [Nat.mul_comm 11,Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    unfold height
    omega
  unfold a at work
  rw [Nat.add_mul,Nat.add_mul]
  have lo := Nat.mul_le_mul_left (B*(Archive.width k+1)) (show 1 ≤ z.1.1.H+1 by omega)
  rw [Nat.mul_one] at lo
  omega

end GMP.Near.Cascade
