import NR53.ExpiryPivot
import NR53.TournamentPaid
import NR53.TournamentNode

/-! Absolute expirations are stored in a tournament tree. A batch changes just the given cells, with arbitrary repetitions allowed. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys.Uncut.Timeline.Track
open Finset Skew Skew.Hubs Front Front.Look Bands BranchOrder Alarm.Segments
open Alarm hiding range
variable {F : Type} [Field F] [DecidableEq F] {a : Track F} {p : Relay.Scan F}
variable {j i k l r c d : ℕ} {b : Bool}
variable {U₀ H₀ : Type} [Fintype U₀] {D₀ : Family F (Fin a.wide) U₀}
  {R₀ : Hubs D₀ H₀} {W₀ : H₀ → Wedge.FamilyOut F (Fin a.wide)}
  {z : Cabinet F}
open Alarm.Segments
open Alarm.Renumber
variable {x : Relay.Book} {y : Relay.Data} {q : Scanner F}
variable {π : Relay.Scan F} {γ : Device F} {J : Issuer F} {δ : ℝ}
variable {I : Type*} {A : I → Track F} {D S : I → ℕ} {T : I → ℝ}

section
open Held.Online.Flex.Mass
open Held.Online.Flex SparseKeys PriorityTree
variable {n t m u : ℕ} {B : PriorityTree.Board} {f g : Mem ℕ} {e : Series}

abbrev NewDates := Series × Mem ℕ
abbrev TreeInput := (ℕ × PriorityTree.Board) × NewDates

def replaceDates (n : ℕ) (b : PriorityTree.Board) (e : Series) (z : Mem ℕ) :=
  scan b (fun i v => PriorityTree.update n v (e.2 i) (z i))

def setDates (x : TreeInput) :=
  replaceDates x.1.1 x.1.2 x.2.1 x.2.2 x.2.1.1

def shortDates (e : Series) (g : Mem ℕ) : NewDates := (e,contents 0 e g)

theorem replace_valid (v : PriorityTree.Valid n f B) (h : Bounded n e) (k : ℕ) (z : Mem ℕ)
    (r : k ≤ e.1) :
    PriorityTree.Valid n (copyList f e z k) (replaceDates n B e z k) := by
  induction k with
  | zero => exact v
  | succ k ih => exact (ih (by omega)).set (h k r) _

theorem date_set (v : PriorityTree.Valid n f B) (h : covered n f g e) :
    PriorityTree.Valid n g (setDates ((n,B),shortDates e g)) := by
  have b := replace_valid v h.1 _ (contents 0 e g) le_rfl
  rw [copy_owners h] at b
  exact b

end

/-! The minimum positive absolute key gives the exact earlier of the width limit and the next opening, including ties. -/
section
open Held.Online.Flex SparseKeys PriorityTree
variable {n t m u : ℕ} {B : PriorityTree.Board} {f g : Mem ℕ} {e : Series}
open Held.Online.Flex.Mass

def waitFor (t u k : ℕ) := if k = 0 then u else min u (k-t)

def timer (n t u : ℕ) (B : PriorityTree.Board) :=
  waitFor t u (PriorityTree.key (PriorityTree.top n B))

/-! The primitive-operation bill for loading all changed priorities is logarithmic per instruction. -/
def treeFee (x : TreeInput) := (x.2.1.1+1)*logFactor x.1.1

theorem repair_dates_paid (F : Type) [Field F] [DecidableEq F] :
    Paid F (@id TreeInput) setDates (fun i => (treeFee i:ℝ)) := by
  let y := fun x : TreeInput => replaceDates x.1.1 x.1.2 x.2.1 x.2.2
  let r := fun x : TreeInput => x.2.1.1
  let T := fun x : TreeInput => (treeFee x:ℝ)
  let U := fun x : TreeInput => (logFactor x.1.1:ℝ)
  have h : Budget U := fun x => by unfold U;exact_mod_cast logFactor_pos x.1.1
  have w (x : TreeInput) : U x ≤ T x :=
    Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have b : Budget T := fun x => (h x).trans (w x)
  have a := Fixed.var (F:=F) (X:=TreeInput)
  refine Paid.loop (s:=y) (n:=r) b h 1 ?_ (a.snd.fst.fst.paid _ b)
    (a.fst.snd.paid _ b) ?_
  · intro i
    rw [Nat.cast_one,one_mul]
    unfold U
    exact_mod_cast (show r i * logFactor i.1.1 ≤ treeFee i from Nat.mul_le_mul_right _ (Nat.le_succ _))
  have f := Fixed.var (F:=F) (X:=(TreeInput × ℕ) × PriorityTree.Board)
  have z := f.fst.fst.snd
  exact paid_update f.fst.fst.fst.fst f.snd (z.fst.snd.get f.fst.snd)
    (z.snd.get f.fst.snd) _ (fun j => h j.1) (fun _ => le_rfl)

/-! A single code takes the current time, remaining width and changed slots. It updates the tree and returns the scalar deadline. -/
abbrev TimerInput := TreeInput × ℕ × ℕ
abbrev TimerResult := PriorityTree.Board × ℕ

theorem fixed_wait (F : Type) [Field F] [DecidableEq F] :
    Fixed F (fun z : (ℕ × ℕ) × ℕ => waitFor z.1.1 z.1.2 z.2) := by
  have u := Fixed.var (F:=F) (X:=(ℕ × ℕ) × ℕ)
  have r := u.snd.dec u.fst.fst
  refine ((u.snd.eq (.num 0)).by_test u.fst.snd
    ((r.lt u.fst.snd).by_test r u.fst.snd)).congr ?_
  intro z
  unfold waitFor
  split_ifs <;> omega

abbrev TimerCode (F : Type) [Field F] [DecidableEq F] := Code F TimerInput TimerResult

end

end NR53.Phys.Uncut.Timeline.Track
