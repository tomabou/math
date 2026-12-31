import NR53.TreeCeilingPath

/-! Every initial pile has height bounded by the total number of positive records, even at a deeply nested column. -/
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
open Held.Online.Flex SparseKeys
variable {n t m u : ℕ} {B : PriorityTree.Board} {f g : Mem ℕ} {e : Series}
open Held.Online.Flex.Mass
open Held.Online
open Alarm.Pilot (fetch)
variable {L : ℕ}
open Held.Online.Sweep
open BranchOrder

theorem height_limit (v : a.Sound) (i : Fin a.wide) :
    (a.start.2 i.val).2.1 ≤ Cruise.initialMass a := by
  obtain ⟨U,H,s,D,R,W,q⟩ := v.base
  let y := currentPin a.wide a.start i
  have b : a.start.1.1.1.1.2.1 y.val = y.val := by
    unfold y
    rw [(printed q.root.data).1,q.root.data.hub]
    simp [Wedge.home,R.own]
  exact BranchOrder.height_le (p:=fun i => a.start.1.1.1.1.2.1 i.val)
    (v.order i) (i:=i) rfl b le_rfl

def maxDepth (z : Cabinet F) :=
  scan 0 (fun j m => if m < (z.2 j).2.1 then (z.2 j).2.1 else m)

def depthLimit (a : Track F) := maxDepth a.start a.wide

theorem depth_ge (e : i < j) : (z.2 i).2.1 ≤ maxDepth z j := by
  induction j with
  | zero => omega
  | succ j ih =>
    change _ ≤ if maxDepth z j < (z.2 j).2.1 then (z.2 j).2.1 else maxDepth z j
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ e) with g|g
    · subst i;split <;> omega
    have := ih g
    split <;> omega

theorem depth_le (u : ∀ i < j, (z.2 i).2.1 ≤ m) : maxDepth z j ≤ m := by
  induction j with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    change (if maxDepth z j < (z.2 j).2.1 then (z.2 j).2.1 else maxDepth z j) ≤ _
    split
    · exact u j (by omega)
    exact ih (fun i h => u i (by omega))

theorem depth_bound (v : a.Sound) : a.depthLimit ≤ Cruise.initialMass a :=
  depth_le (fun i h => height_limit v ⟨i,h⟩)

theorem depth_prepared (a : Track F) : a.preparedOrder a.depthLimit :=
  fun _ h => depth_ge (z:=a.start) h

/-! The depth parameter is computed by a scalar maximum scan on the launch. Initial path heights are ordinary memory cells. -/
abbrev DepthCode (F : Type) [Field F] [DecidableEq F] :=
  Code F (Launch F) (StartPort F)

theorem depth_paid (A : I → Track F) :
    Paid F (fun i => (A i).launch) (fun i => (A i).startInput (A i).depthLimit)
      (fun i => (((A i).wide+1:ℕ):ℝ)) := by
  have x := Fixed.var (F:=F) (X:=Launch F)
  have f := Fixed.var (F:=F) (X:=(Launch F × ℕ) × ℕ)
  have y := (f.fst.fst.snd.fst.snd.get f.fst.snd).snd.fst
  have u := (f.snd.lt y).by_test y f.snd
  have b : Budget (fun i => (((A i).wide+1:ℕ):ℝ)) := fun i => by simp
  exact Paid.input.pair (x.fst.snd.fst.payScan (.num 0) u _ b
    (fun i => Nat.cast_le.mpr (Nat.le_succ _)))

theorem depth_code (F : Type) [Field F] [DecidableEq F] :
    ∃ (q : DepthCode F) (C : ℕ), ∀ a : Track F,
      (q.run a.launch).1 = a.startInput a.depthLimit ∧ (q.run a.launch).2 ≤ C*(a.wide+1) := by
  obtain ⟨q,C,e⟩ := depth_paid (@id (Track F))
  refine ⟨q,C,fun a => ⟨(e a).1,?_⟩⟩
  apply Nat.cast_le (α:=ℝ) |>.mp
  rw [Nat.cast_mul]
  exact (e a).2

end NR53.Phys.Uncut.Timeline.Track
