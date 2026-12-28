import GMP.Near.Archive.Probes

/-!
# A checked one-coordinate builder

The stage retains both tapes and the sorted event order. The same
journal supports all offline answers and the construction of the
top-down routing table.
-/

namespace GMP.Near.Archive

open GMP.Cluster GMP.Cost GMP.Near.Fixed GMP.Near.Codec GMP.Near.Visit
open GMP.Near.Sample GMP.Reduction.ArrayCode

abbrev Job (k : ℕ) := Input k × Tape × Tape
abbrev Kind (k : ℕ) := Job k × Virtual.Data
abbrev Data := (Tape × Tape) × Virtual.Data × Array ℕ × Array ℕ

def plan {k : ℕ} (z : Job k) : Virtual.Plan :=
  let c := z.1.1
  (c.N,(z.1.2.1,c.G,c.K,c.H),c.s,z.2)

def raw (k : ℕ) (z : Job k) := Virtual.setup (plan z)

def jump (k : ℕ) (z : Kind k) :=
  Cost.bind (Cost.size z.2.1) fun n =>
  Jump.setup ((z.1.1.1.D,n),z.2.2.2.1)

def lookup (k : ℕ) (z : Kind k × ℕ) :=
  Virtual.current z.1.2.2.2.1 (Virtual.probe z.1.2.1 z.2)

def queryCount (k : ℕ) (z : Kind k) := z.1.2.2.size

variable {F : Type} [Field F] [DecidableEq F]

def lookupFormula (k : ℕ) : Formula F (lookup k) := by fixed_formula

def queryFormula (k : ℕ) : Formula F (queryCount k) := by fixed_formula

variable (F) in
def answers (k : ℕ) := table (queryFormula (F := F) k) (lookupFormula k) 0

variable (F) in
def build (f : Bool) (k : ℕ) :=
  stage (stage (tokens F f k) (probes F k)) (stage (raw k) (Fixed.both (jump k) (answers F k)))

theorem checkedRaw (k : ℕ) : Checked F (fun z => keep z (raw k z)) := by
  have a : Move F (fun z : Job k => ((z.1.1.1,z.1.2.2),plan z)) := by
    simp only [plan,Config.N,Config.G,Config.K,Config.H,Config.s]
    certify_cost
  have b : Move F (fun z : ((ℕ × ℕ × ℕ × ℕ × ℕ) × Sheet k) × Virtual.Plan =>
      (((z.1.1,z.2.2.2.1),z.2.2.1.1,z.1.2),z.2.2.2.2)) := by certify_cost
  exact checkedFocus a b (fun _ => rfl) Virtual.checkedSetup

theorem checkedJump (k : ℕ) : Checked F (fun z => keep z (jump k z)) := by
  have a : Move F (fun z : Kind k × ℕ =>
    ((z.1.1,z.1.2.1,z.1.2.2.1,z.1.2.2.2.2),(z.1.1.1.1.1.2.2.2.1,z.2),z.1.2.2.2.1)) := by
    certify_cost
  have b : Move F (fun z : (Job k × Tape × Array ℕ × Tape) × Jump.Input =>
    ((z.1.1,z.1.2.1,z.1.2.2.1,z.2.2,z.1.2.2.2),z.2.1.2)) := by certify_cost
  have run := checkedFocus a b (fun _ => rfl) Jump.checkedSetup
  unfold jump
  apply letKeep
  · exact .size (.fst (.snd .arg))
  exact .output run (.split .fst .arg)

theorem checkedAnswers (k : ℕ) : Checked F (fun z => keep z (answers F k z)) :=
  checkedTable (queryFormula k) (lookupFormula k) 0

theorem checkedBuild (f : Bool) (k : ℕ) :
    Checked F (fun z => keep z (build F f k z)) :=
  checkedStage (checkedStage (checkedTokens f k) (checkedProbes k))
    (checkedStage (checkedRaw k) (Fixed.checkedBoth (checkedJump k) (checkedAnswers k)))

end GMP.Near.Archive
