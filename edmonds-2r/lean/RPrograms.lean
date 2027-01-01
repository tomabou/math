import RProof

/-!
# Closed, dimension-independent control

Each controller is a single finite syntax tree. The environment
contains three natural numbers and the tape initially contains
the input entries. A match accounts for every field operation and
every possible result of a zero test.
-/
set_option autoImplicit false
namespace SymbolicRank.Indexed
open Uniform Edmonds

def dims (m n p : ℕ) := Word.pair (.num m) (.pair (.num n) (.num p))

structure Controllers where
  withGrid : Cmd
  overQ : Cmd
  anyField : Cmd

def Implements (c : Cmd) (a : Algorithm) :=
  ∀ m n p, Same answer (a m n p) (c.erase (dims m n p))

structure Realizes (c : Controllers) : Prop where
  withGrid : Implements c.withGrid Job.supplied
  overQ : Implements c.overQ Job.rational
  anyField : Implements c.anyField Job.arbitrary

abbrev Shape := ℕ × ℕ × ℕ

def input : Env Shape := fun x => dims x.1 x.2.1 x.2.2

def dimensionM : Num input (fun w => w.1) :=
  ⟨.apply .fst .arg .arg,fun _ => rfl⟩

def dimensionN : Num input (fun w => w.2.1) :=
  ⟨.apply .fst (.apply .snd .arg .arg) .arg,fun _ => rfl⟩

def dimensionP : Num input (fun w => w.2.2) :=
  ⟨.apply .snd (.apply .snd .arg .arg) .arg,fun _ => rfl⟩

/-- Keep the implementation executable while preventing unification from
expanding the complete syntax tree in downstream proofs. The checked
value contains its realization proof and is built without an oracle. -/
private opaque compiled : {c : Controllers // Realizes c} := by
  obtain ⟨g,hg⟩ := Makes.supplied dimensionM dimensionN dimensionP
  obtain ⟨q,hq⟩ := Makes.rational dimensionM dimensionN dimensionP
  obtain ⟨a,ha⟩ := Makes.arbitrary dimensionM dimensionN dimensionP
  exact ⟨⟨g,q,a⟩,fun m n p => hg (m,n,p),fun m n p => hq (m,n,p),
    fun m n p => ha (m,n,p)⟩

/-- Project the commands from the proof-carrying compiler result. -/
def algorithms : Controllers := compiled.val

theorem realized : Realizes algorithms := compiled.property

end SymbolicRank.Indexed
