import NR53.StrandJoined
import NR53.StrandBallot
import NR53.CueSource

/-! A compact representation of live flags. The implicit key array is never materialized. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve.Strand
open Front OrderTree Splice Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k i j s t l : ℕ} {d : Ids}
variable {H : ℕ} {a : Strip F} {b : Fin n → Fin n} {l₁ : Union.Links}
open Skew.Hubs.Strand

variable {hub seen key : Mem ℕ} {win : Mem ℕ × Mem ℕ × Mem ℕ × Mem ℕ}

abbrev Display (F : Type) := (Strip F × ℕ) × Union.Links × Tally
def view (a : Strip F) (H : ℕ) (v : Links) (hub seen : Mem ℕ) : Display F :=
  ((a,H),v.1,answers a v.2 (Union.find v.1 H) hub seen)
def decideAt (z : Display F) (i : ℕ) := flag z.2.2 (Union.find z.2.1 z.1.2 i) i
def display (a : Strip F) (H : ℕ) (d : Ids) (m : ℕ) (hub : Mem ℕ) :=
  view a H (make a H d) hub (bucket hub (fun _ => true) m)
def edits (a : Strip F) (i u v : ℕ) (x y : Bool) : Cue.Item :=
  let j := other a i
  ((Cue.bent a i && !x,i),(Cue.bent a i && y,j),decide (0 < v),
    Cue.earlier a.1.2.2.1 i j u v)
def read (z : Display F) (i : ℕ) :=
  let a := z.1.1
  edits a i (whenOn a i) (whenOn a (other a i)) (decideAt z i) (decideAt z (other a i))

theorem agree (z : Display F) (v : MapData F) (i : ℕ)
    (h : Cue.bent z.1.1 i = true →
      decideAt z i = oldAt v i ∧ decideAt z (other z.1.1 i) = oldAt v (other z.1.1 i)) :
    read z i = Cue.read z.1.1 v i := by
  by_cases b : Cue.bent z.1.1 i = true
  · rw [read]
    rw [(h b).1,(h b).2]
    rfl
  simp only [read,edits,Cue.read,Cue.dataAt,other,Bool.eq_false_iff.mpr b,Bool.false_and]
  rfl

end NR53.Reserve.Strand
