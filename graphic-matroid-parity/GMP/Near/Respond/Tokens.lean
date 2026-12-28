import GMP.Near.Partition.BuildCost

/-!
# Marks of the incoming row

The choice of point or path is reversed at query time. Both tapes
contain only a fixed number of scalar records.
-/

namespace GMP.Near.Respond

open GMP.Cluster GMP.Cost GMP.Near.Fixed GMP.Near.Visit GMP.Near.Codec GMP.Near.Route
open GMP.Near.Sample GMP.Near.Partition GMP.Reduction.ArrayCode

abbrev Problem (k : ℕ) := (Cascade.Directory.Context × Cascade.Directory.State) × Row k
abbrev Tokens := Tape × Tape
abbrev Marked (k : ℕ) := Problem k × Tokens

def Problem.z {k : ℕ} (p : Problem k) := p.1.1
def Problem.w {k : ℕ} (p : Problem k) := p.1.2
def Problem.q {k : ℕ} (p : Problem k) := p.2

def problem {k : ℕ} (z : Both k) (w : Cascade.Directory.State) (q : Row k) : Problem k :=
  ((context z,w),q)

structure Valid {k : ℕ} (f : Bool) (p : Problem k) (R K : ℕ) : Prop where
  table : Cascade.Directory.Ready p.z R K
  progress : Cascade.Directory.Progress p.z K p.z.L p.w
  sound : Typed.Sound p.z.x R K
  next : Typed.Sound p.z.y p.z.M K
  owner : p.q.1 < R
  first : ValidPayload p.z.x.N (left p.q)
  second : ValidPayload p.z.y.N (right p.q)
  enough : Cascade.Enough p.z.x K
  fit : p.z.x.H ≤ p.z.x.D^36
  fits : p.z.y.H ≤ p.z.y.D^36

def leftAt (f : Bool) (k : ℕ) (v : Problem k × ℕ) : Token :=
  (0,token (!f) k (v.1.1.1.x.s,left v.1.2,v.2))

def rightAt (f : Bool) (k : ℕ) (v : Problem k × ℕ) : Token :=
  (0,token (!f) k (v.1.1.1.y.s,right v.1.2,v.2))

def MarksAt {k : ℕ} (f : Bool) (p : Problem k) (t : Tokens) :=
  Records p.z.x (0,t.1) (!f) (left p.q) ∧ Records p.z.y (0,t.2) (!f) (right p.q)

section Syntax
variable {F : Type} [Field F] [DecidableEq F]

def leftFormula (f : Bool) (k : ℕ) : Formula F (leftAt f k) := by
  fixed_formula [tokenFormula (F := F) (!f) k]

def rightFormula (f : Bool) (k : ℕ) : Formula F (rightAt f k) := by
  fixed_formula [tokenFormula (F := F) (!f) k]

variable (F) in
def tokens (f : Bool) (k : ℕ) :=
  Fixed.both (table (Cascade.fixedCount (F := F) (arity k)) (leftFormula f k) (0,0))
    (table (Cascade.fixedCount (F := F) (arity k)) (rightFormula f k) (0,0))

theorem checkedTokens (f : Bool) (k : ℕ) : Checked F (fun z => keep z (tokens F f k z)) :=
  checkedBoth (checkedTable (Cascade.fixedCount _) (leftFormula f k) _)
    (checkedTable (Cascade.fixedCount _) (rightFormula f k) _)

end Syntax

variable {k R K : ℕ} {f : Bool} {p : Problem k} {t : Tokens}

theorem valid_problem {z : Both k} {w : Cascade.Directory.State} {g : Graph} {q : Row k}
    (h : Indexed f z g w) (v : Legal z.1.1.1.1.1 z.1.1.R q) :
    Valid f (problem z w q) z.1.1.R z.1.1.config.K := by
  have eq : z.1.1.config = config z.1.1.1 := h.data.first.config
  refine ⟨h.data.ready,h.progress,h.data.first.built.sound,h.data.built.sound,v.1,?_,?_,?_,
    h.data.first.built.fit,h.data.built.fit⟩
  · change ValidPayload z.1.1.config.N (left q)
    rw [eq]
    exact legal_left v
  · change ValidPayload z.1.1.config.N (right q)
    rw [eq]
    exact legal_right v
  change Cascade.Enough (z.1.2.frame z.1.1.config) z.1.1.config.K
  rw [eq]
  exact enough _ _

theorem tokens_spec (F : Type) [Field F] [DecidableEq F] (f : Bool) (k : ℕ) :
    ∃ C : ℕ, ∀ p : Problem k,
      let a := tokens F f k p
      MarksAt f p a.1 ∧ a.2 ≤ C := by
  obtain ⟨A,left⟩ := table_spec (Cascade.fixedCount (F := F) (arity k)) (leftFormula f k) (0,0)
  obtain ⟨B,right⟩ := table_spec (Cascade.fixedCount (F := F) (arity k)) (rightFormula f k) (0,0)
  refine ⟨A*(arity k+1)+B*(arity k+1)+2,?_⟩
  intro p
  obtain ⟨l,x⟩ := left p
  obtain ⟨r,y⟩ := right p
  simp only [tokens,Fixed.both,Cost.bind,ret]
  refine ⟨⟨?_,?_⟩,by omega⟩
  · intro j hj
    simp only [atRank,item,Nat.zero_add,l.cell _ hj,Option.getD_some]
    rfl
  intro j hj
  simp only [atRank,item,Nat.zero_add,r.cell _ hj,Option.getD_some]
  rfl

end GMP.Near.Respond
