import GMP.Near.Tiny.Edit
import GMP.Near.Tiny.Size

/-!
# Full universal table

Each response consists of a one-based candidate (zero on failure),
two possible successor states and the possibly extended local
exclusion. The caller decides which transition, if any, to retain.
-/

namespace GMP.Near.Tiny

open GMP.Near.Micro GMP.Cost GMP.Queries.Digit GMP.Near.Fixed GMP.Reduction.ArrayCode

abbrev Reply := ℕ × ℕ × ℕ × ℕ
abbrev Table := Header × Array Reply

def extend (x : Edit) := nextColor (excluded x.1.2) x.2.2
def finish (x : Edit) : Reply := (x.2.1,rewriteState false x,rewriteState true x,extend x)
def reply (x : Probe) := finish (x,find x)

def finishCode : Code editSize finish := by
  let i : Code editSize (fun x => x.2.1) := Code.fixed _ (by fixed_formula)
  let e : Code editSize extend := Code.fixed _ (by fixed_formula)
  unfold finish
  exact i.both ((editCode false).both ((editCode true).both e))

def replyCode : Code size reply := findCode.bind finishCode

abbrev Address := Header × ℕ

def unpack (z : Address) : Probe := (z.1.1,decode z.1 z.2)
def value (z : Address) := reply (unpack z)

def unpackCode : Code (fun z => radix z.1.1) unpack := Code.fixed _ (by fixed_formula)
def valueCode : Code (fun z => radix z.1.1) value := unpackCode.thenRun replyCode (Poly.param _)

def blank : Reply := (0,0,0,0)
def generate := Micro.staged blank headerCode amount valueCode

theorem checkedGenerate : Checked Bit (fun d => keep d (generate d)) :=
  checkedStaged (by certify_cost) blank headerCode amount valueCode

structure Built (d : Shape) (t : Table) : Prop where
  first : t.1 = header d
  read : Micro.Table (capacity (header d)) (fun i => value (header d,i)) t.2

def work (d : Shape) (k : ℕ) := (radix d+1)^k*(2^(24*radix d^4)+1)

theorem generate_spec : ∃ c k, ∀ d,
    Built d (generate d).1 ∧ (generate d).2 ≤ c*work d k := by
  obtain ⟨c,k,ok⟩ := staged_spec blank headerCode amount valueCode (fun _ => le_rfl)
  refine ⟨c,k,?_⟩
  intro d
  obtain ⟨h,r,t⟩ := ok d
  refine ⟨⟨h,r⟩,t.trans ?_⟩
  rw [work,← Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (capacity_le d) _)

def fetch (z : Table × Packet) := z.1.2[address z.1.1 z.2]?.getD blank
def fetchFormula : Formula Bit fetch := by fixed_formula

theorem Built.access {d : Shape} {t : Table} {q : Packet}
    (h : Built d t) (ok : Fits d q) : fetch (t,q) = reply (d,q) := by
  simp only [fetch,h.first,h.read.read blank _ ok.encode.1,value,unpack,ok.encode.2]
  rfl

end GMP.Near.Tiny
