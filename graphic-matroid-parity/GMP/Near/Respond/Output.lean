import GMP.Near.Respond.Stations

/-!
# The reply array

Each host station contributes one direct-terminal slot and one block
for each possible row column. Every unused entry is directed to an
isolated vertex with no registered row.
-/

namespace GMP.Near.Respond

open GMP.Cluster GMP.Cost GMP.Near.Fixed GMP.Near.Visit GMP.Near.Codec GMP.Near.Route
open GMP.Near.Partition GMP.Reduction.ArrayCode

abbrev Message := Typed.Vertex × Bool

def limit (f : Bool) (k : ℕ) := 32*capacity (!f) k
def block (f : Bool) (k : ℕ) := limit f k+1
def size (f : Bool) (k : ℕ) (v : Data k) := count k v*block f k

def early {k : ℕ} (v : Data k) (s : Stop) := Typed.early (Visit.cell v.1.z.x s.1)
def combine {k : ℕ} (v : Data k) (f : Bool) (s : Stop) (a : ℕ) (b : Bool) :=
  bits (response f (v.1.z.x,s,a)) b

def message (f : Bool) (k : ℕ) (y : Data k × ℕ × ℕ) : Message :=
  let s := station f k (y.1,y.2.1)
  let t := y.2.2
  if t = limit f k then
    if s.2.2.1 then (early y.1 s,false) else (Partition.skip,false)
  else if s.2.1 then
    let a := t/capacity (!f) k
    let j := t%capacity (!f) k
    let o := offer f k (y.1,y.2.1,a,j)
    if o.1 then (o.2.1,combine y.1 f s a o.2.2) else (Partition.skip,false)
  else (Partition.skip,false)

def stamp {k : ℕ} (v : Data k) (m : Message) := (Typed.root v.1.z.y m.1,m.2)

def send (f : Bool) (k : ℕ) (y : Data k × ℕ) :=
  let i := y.2/block f k
  let t := y.2%block f k
  let m := message f k (y.1,i,t)
  stamp y.1 m

section Syntax
variable {F : Type} [Field F] [DecidableEq F]

def sizeFormula (f : Bool) (k : ℕ) : Formula F (size f k) := by
  change Formula F (fun v : Data k =>
    stations k v.1.1.1.x.H*block f k)
  fixed_formula

def messageFormula (f : Bool) (k : ℕ) : Formula F (message f k) := by
  fixed_formula [stationFormula (F := F) f k,offerFormula (F := F) f k,
    responseFormula (F := F) f]

def sendFormula (f : Bool) (k : ℕ) : Formula F (send f k) := by
  change Formula F (fun y : Data k × ℕ =>
    let i := y.2/block f k
    let t := y.2%block f k
    let m := message f k (y.1,i,t)
    (Typed.position y.1.1.1.1.y.D m.1 0,m.2))
  fixed_formula [messageFormula (F := F) f k]

variable (F) in
def reply (f : Bool) (k : ℕ) :=
  table (sizeFormula (F := F) f k) (sendFormula f k) (0,false)

theorem checkedReply (f : Bool) (k : ℕ) : Checked F (fun v => keep v (reply F f k v)) :=
  checkedTable (sizeFormula f k) (sendFormula f k) _

end Syntax

def Sent {k : ℕ} (f : Bool) (v : Data k) (a : Reply) :=
  Exact (size f k v) (fun i => send f k (v,i)) a

def factor (f : Bool) (k : ℕ) := arity k*5*block f k

theorem size_eq {k : ℕ} (f : Bool) (v : Data k) : size f k v = factor f k*(v.1.z.x.H+1) := by
  unfold size count stations steps factor
  ac_rfl

theorem block_pos (f : Bool) (k : ℕ) : 0 < block f k := Nat.succ_pos _

theorem capacity_pos (f : Bool) (k : ℕ) : 0 < capacity f k := by
  cases f <;> simp only [capacity,choices,Bool.false_eq_true,ite_false,ite_true] <;> positivity

theorem reply_spec (F : Type) [Field F] [DecidableEq F] (f : Bool) (k : ℕ) :
    ∃ C : ℕ, ∀ v : Data k,
      let a := reply F f k v
      Sent f v a.1 ∧ a.2 ≤ C*(v.1.z.x.H+1) := by
  obtain ⟨A,work⟩ := table_spec (sizeFormula (F := F) f k) (sendFormula f k) (0,false)
  refine ⟨A*(factor f k+1),?_⟩
  intro v
  obtain ⟨exact,cost⟩ := work v
  refine ⟨exact,cost.trans ?_⟩
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  rw [size_eq,Nat.add_mul]
  omega

end GMP.Near.Respond
