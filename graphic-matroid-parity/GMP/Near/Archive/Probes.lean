import GMP.Near.Archive.Tokens

/-!
# Inorder probes for all pairs of marks
-/

namespace GMP.Near.Archive

open GMP.Cluster GMP.Cluster.Inorder GMP.Cost GMP.Near.Fixed GMP.Near.Codec GMP.Near.Visit
open GMP.Near.Sample GMP.Reduction.ArrayCode

def width (k : ℕ) := arity k * arity k

def count (k : ℕ) (z : Input k × Tape) := z.1.2.2.size * width k

def ancestor (z : Store × ℕ × ℕ) := (lca z.1 z.2.1 z.2.2).1

def probeAt (k : ℕ) (z : Store × Marks × ℕ) := Visit.key z.1 z.2.1 (arity k) z.2.2

def emitProbe (k : ℕ) (z : (Input k × Tape) × ℕ) :=
  let s := z.1.1
  let l := z.1.2
  let i := z.2/width k
  let j := z.2%width k
  let offset := i*arity k
  ((item l offset).1,probeAt k (s.1.s,(offset,l),j))

section Syntax
variable {F : Type} [Field F] [DecidableEq F]

def ancestorFormula : Formula F ancestor := Formula.lift exprLca

def countFormula (k : ℕ) : Formula F (count k) := by fixed_formula

def probeFormula (k : ℕ) : Formula F (probeAt k) := by
  change Formula F (fun z : Store × Marks × ℕ =>
    let x := (leafNode z.1 (atRank z.2.1 (z.2.2/arity k))).1
    let y := (leafNode z.1 (atRank z.2.1 (z.2.2%arity k))).1
    let w := ancestor (z.1,x,y)
    pos z.1 w)
  fixed_formula [ancestorFormula (F := F)]

def emitProbeFormula (k : ℕ) : Formula F (emitProbe k) := by
  fixed_formula [probeFormula (F := F) k]

variable (F) in
def probes (k : ℕ) :=
  table (countFormula (F := F) k) (emitProbeFormula k) (0,0)

theorem checkedProbes (k : ℕ) : Checked F (fun x => keep x (probes F k x)) :=
  checkedTable (countFormula k) (emitProbeFormula k) _

end Syntax

structure Probes {k : ℕ} (s : Input k) (l q : Tape) : Prop where
  size : q.size = s.2.2.size * width k
  fit : Fits s.2.1 s.1.K q
  entry : ∀ i < s.2.2.size, ∀ j < width k,
    item q (i*width k+j) = ((clip s i).1,Visit.key s.1.s (marks k l i) (arity k) j)

variable {k i j : ℕ} {s : Input k} {l q : Tape} {f : Bool}

theorem width_pos (k : ℕ) : 0 < width k := Nat.mul_pos (arity_pos _) (arity_pos _)

theorem key_valid {N K H : ℕ} {s : Store} {m : Marks} (tree : Physical s N K H)
    (r : ∀ i < arity k, Valid N (atRank m i)) (hj : j < width k) :
    Valid K (Visit.key s m (arity k) j) := by
  have a := r _ (idiv hj (arity_pos k))
  have b := r _ (imod j (arity_pos k))
  have valid := (tree.pivot a b).1
  exact (zone_pos tree.toLayout valid).valid tree.toLayout valid

theorem probes_exact (v : ValidInput s) (t : Tokens s f l)
    (out : Exact (count k (s,l)) (fun i => emitProbe k ((s,l),i)) q) : Probes s l q := by
  have all (i) (hi : i < s.2.2.size) (j) (hj : j < width k) :
      item q (i*width k+j) = ((clip s i).1,Visit.key s.1.s (marks k l i) (arity k) j) := by
    have lt : i*width k+j < count k (s,l) := pack_lt hi hj
    have first := t.entry i hi 0 (arity_pos k)
    rw [Nat.add_zero] at first
    simp only [item,out.cell _ lt,Option.getD_some,emitProbe,pair_div _ hj,pair_mod _ hj,
      show l[i*arity k]?.getD (0,0) = _ from first,probeAt,marks]
  refine ⟨out.size,?_,all⟩
  intro i hi
  have lt := idiv (hi.trans_eq out.size) (width_pos k)
  have small := imod i (width_pos k)
  have val := all _ lt _ small
  rw [iadd] at val
  rw [val]
  exact ⟨(v.clips _ lt).1,key_valid v.setup.tree (fun _ => t.rank v lt) small⟩

theorem probes_spec (F : Type) [Field F] [DecidableEq F] (k : ℕ) :
    ∃ C : ℕ, ∀ (s : Input k) l, ValidInput s → Tokens s f l →
      let z := probes F k (s,l)
      Probes s l z.1 ∧ z.2 ≤ C*(s.2.2.size+1) := by
  obtain ⟨C,all⟩ := table_spec (countFormula (F := F) k) (emitProbeFormula k) (0,0)
  refine ⟨C*(width k+1),?_⟩
  intro s l v t
  obtain ⟨out,cost⟩ := all (s,l)
  refine ⟨probes_exact v t out,cost.trans ?_⟩
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  simp only [count,Nat.mul_comm s.2.2.size,Nat.add_mul,Nat.mul_add]
  omega

end GMP.Near.Archive
