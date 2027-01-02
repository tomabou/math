import NR53.AvocetNames
import NR53.AvocetShears
import NR53.GodwitReport
import NR53.CurlewResume

/-! The preceding step supplied enough keys to cover every current relabeling. The entering edits use that list and the current support of the guide. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look.ScanEnv
open Finset Reserve Alarm OrderTree Reserve.Splice Reserve.Bundle Reserve.Head
open Skew Skew.Hubs Wedge Skew.Hubs.Delayed Scope
open Stages Phys Phys.Bands Activity Pilot
variable {F X : Type} [Field F] [DecidableEq F] {n : ℕ} {U H : Type} [Fintype U]
  {D : Family F (Fin n) U} {R : Hubs D H} {x : Cabinet F} {P : H → FamilyOut F (Fin n)}
  {w : Look R x P} {c : w.ScanEnv} {u v z : c.Place} {i : Fin n} {K C k t τ b e l j r m : ℕ}
open Skew.Hubs.EndTime Wedge.Ladder Reserve.Recall Skew.Hubs.Guide Classical
open Phys.Uncut Phys.Reader.Collect Reserve.Borders
variable {ds : List Alarm.Record} {d₈ : Alarm.Record} {ρ₀ : Fin n → ℕ}
  {level₀ steps₀ dim₀ D₆ : ℕ} {base₀ : Mem ℕ} {T₀ : Finset ℕ}
  {v₇ : Continuation F} {al : Alert F} {x₀ : Cabinet F}
  {alerts : Mem (Alert F)} {p₀ : ScanPlan} {a₀ : Mem (Continuation F)}
open Reserve.Strand
variable {π₆ : Alarm.Plan} {r₁ s₁ : Mem F} {u₆ : Shears F}
  {v₈ : Continuation F} {b₅ : Reserve.Shelf} {z₆ : Finset (Fin n)}
open Pulse.Journal EchoCheck
variable {c₇ : PriceIndex} {p₇ : PriceClock} {ζ₇ : Held.Frame F} {σ₇ : Stream.Stamp}
  {I : Type*} {T : I → ℝ}
variable (y : Look w.peel.hubs (hopBack x) w.peel.parts)
  {δ₈ : ℕ} {z₁ : Ids} {f₁ : Mem F}
open Phys.Uncut.Timeline.Track SparseKeys
variable {Y Z : Type} {d₉ : Ids} {θ : Finset ℕ} {χ : Fin n → Prop}
  {a₉ : X} {test₉ : X → ℕ → Bool} {read₉ : X → ℕ → Y}
  {zero₉ : Y} {fb₉ : Mem Y}
open Held.Online.Flex.Mass
variable {fine coarse : Fin n → Fin n} {l₁ l₂ p₁ p₂ : Mem ℕ} {c₁ : Fin n → F}
  {f₅ : Held.Offset F} {pr : Mem (Pile F)} {γ₁ : Filing} {j₉ : Mem ℕ}
  {φ₁ : X → ℕ → F}
variable {q₅ : Pocket F} {t₉ : Mem (ℕ × F)} {r₆ : Held.Frame F}
  {j₁ : Ids}

def Marked (w : Look R x P) (d : Ids) :=
  ∀ i : Fin n, i ∈ w.relabeled → occurs d i.val

theorem Reports.marked (a : Reports w y b₅) : Marked y b₅.1 := a.after

abbrev EntryBatch (F : Type) :=
  (ℕ × Ids) × (Mem ℕ × Mem ℕ) × Shears F

def entryBatch (n : ℕ) (d : Ids) (v : Continuation F) (a : Shears F) : EntryBatch F :=
  ((n,d),(v.2.2.2.1,(scopeOf v).1.1),a)

def enteringEdits (b : EntryBatch F) : Edits F :=
  (pinEdits (b.1,b.2.1),offsetEdits upCoeff ((b.1.1,b.2.2.2.1),b.2.1.2,b.2.2.1))

theorem entering_spec (a : Carries w level₀ base₀ ρ₀ T₀ v₇)
    (q : ShearsFor w u₆) (e : Marked w d₉) (z : Denotes x n q₅) (f : Held.Frame F) :
    let l := Uncut.labels (Uncut.control x f q₅)
    let g := entering (Uncut.control x f q₅)
    enteringEdits (entryBatch n d₉ v₇ u₆) =
      Timeline.Track.edits (Timeline.Track.addresses (alteredAt (n+1) (owners x) l))
        (Timeline.Track.addresses (nonzeroAt (n+1) g)) l g := by
  have b (i : Fin n) : v₇.2.2.2.1 i.val = (Wedge.home R i).val := by
    rw [a.keys]
    exact w.state.root.data.hub i
  have h (i : Fin n) (r : Wedge.home R i ≠ w.guide.stage.pin i) :=
    e i (mem_filter.mpr ⟨mem_univ _,r⟩)
  have k := pinEdits_in (owner_labels (z:=x) w.state.root.data) (marks_stage w z f)
    b a.counts.1.key h
  exact Prod.ext k (offset_in a.counts.1 q (enter_correct w z f))

/-! The entering and leaving data use one shared pin array. The release list covers both the restored coefficients and all changes of the keys. -/
abbrev ExitBatch (F : Type) := (ℕ × Ids) × Mem ℕ × Mem ℕ × Mem (Pile F)

def exitBatch (n : ℕ) (d : Ids) (v : Continuation F) (b : Mem ℕ) (h : Mem (Pile F)) :
    ExitBatch F :=
  ((n,d),(scopeOf v).1.1,b,h)

def leavingEdits (b : ExitBatch F) : Edits F :=
  (pinEdits (b.1,b.2.1,b.2.2.1),offsetEdits downCoeff (b.1,b.2.1,b.2.2.2))

theorem leaving_spec (a : Carries w level₀ base₀ ρ₀ T₀ v₇)
    (q : Releases w d₉) (u : ReadsCoeff w pr) (z : Denotes x n q₅)
    (f : Held.Frame F) (p : ∀ i : Fin n, t₉ i.val = topValues x i.val) :
    let l := Uncut.labels (Uncut.control x f q₅)
    let g := leaving (backInput x f q₅ t₉)
    leavingEdits (exitBatch n d₉ v₇ (hopBack x).1.1.1.1.2.1 pr) =
      Timeline.Track.edits (Timeline.Track.addresses (alteredAt (n+1) (owners (hopBack x)) l))
        (Timeline.Track.addresses (nonzeroAt (n+1) g)) (owners (hopBack x)) g := by
  have h (i : Fin n) (r : w.childHub i ≠ w.guide.stage.pin i) :=
    q.every i (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,Ne.symm r⟩))
  have k := pinEdits_out (owner_labels (z:=hopBack x) w.next.root.data) (marks_stage w z f)
    (fun i => w.next.root.lit.hub i) a.counts.1.key h
  exact Prod.ext k (offset_out a.counts.1 q u (leave_correct w z f p))

/-! Both lists are filtered by elementary tests, sorted, and read into the required arrays. Only the lengths of the supplied lists contribute. -/
def sendPrice (n k : ℕ) := 3 * logFactor n * (k+2)

theorem sendPrice_pos (n k : ℕ) : 0 < sendPrice n k :=
  Nat.mul_pos (Nat.mul_pos (by decide) (logFactor_pos _)) (Nat.succ_pos _)

theorem sendPrice_covers (n : ℕ) (h : k ≤ l) : sortCost (n+1) k ≤ sendPrice n l := by
  have y := Nat.log_mono_right (b:=2) (show n+1+2 ≤ (n+2)*2 by omega)
  rw [Nat.log_mul_base (by decide) (by omega)] at y
  have a : SparseKeys.depth (n+1) ≤ 3 * logFactor n := by
    have w := logFactor_pos n
    unfold SparseKeys.depth
    unfold logFactor at w ⊢
    omega
  exact Nat.mul_le_mul a (Nat.add_le_add_right h 2)

def entryPrice (z : EntryBatch F) := sendPrice z.1.1 (z.1.2.1+z.2.2.2.1.1)
def exitPrice (z : ExitBatch F) := sendPrice z.1.1 z.1.2.1

theorem entry_program (F : Type) [Field F] [DecidableEq F] :
    ∃ (p : Code F (EntryBatch F) (Edits F)) (C : ℕ), ∀ z,
      (p.run z).1 = enteringEdits z ∧ (p.run z).2 ≤ C*entryPrice z := by
  let T := fun z : EntryBatch F => (entryPrice z:ℝ)
  have h : Budget T := Budget.of_nat (fun _ => sendPrice_pos ..)
  have x := Paid.input (F:=F) (a:=id (α:=EntryBatch F)) (T:=T)
  have a := (x.fst.pair x.snd.fst).seq (pay_pinEdits _ h
    (fun _ => Nat.cast_le.mpr (sendPrice_covers _ (Nat.le_add_right ..))))
  have v := (x.fst.fst.pair x.snd.snd.snd.fst).pair (x.snd.fst.snd.pair x.snd.snd.fst)
  have b := v.seq (pay_offsetEdits (φ₁:=upCoeff) _ (fixed_upCoeff F) h
    (fun _ => Nat.cast_le.mpr (sendPrice_covers _ (Nat.le_add_left ..))))
  obtain ⟨p,C,r⟩ := a.pair b
  refine ⟨p,C,fun z => ⟨(r z).1,?_⟩⟩
  exact_mod_cast (show ((p.run z).2:ℝ) ≤ C*(entryPrice z:ℝ) from (r z).2)

theorem exit_program (F : Type) [Field F] [DecidableEq F] :
    ∃ (p : Code F (ExitBatch F) (Edits F)) (C : ℕ), ∀ z,
      (p.run z).1 = leavingEdits z ∧ (p.run z).2 ≤ C*exitPrice z := by
  let T := fun z : ExitBatch F => (exitPrice z:ℝ)
  have h : Budget T := Budget.of_nat (fun _ => sendPrice_pos ..)
  have x := Paid.input (F:=F) (a:=id (α:=ExitBatch F)) (T:=T)
  have a := (x.fst.pair (x.snd.fst.pair x.snd.snd.fst)).seq (pay_pinEdits _ h
    (fun _ => Nat.cast_le.mpr (sendPrice_covers _ le_rfl)))
  have v := x.fst.pair (x.snd.fst.pair x.snd.snd.snd)
  have b := v.seq (pay_offsetEdits (φ₁:=downCoeff) _ (fixed_downCoeff F) h
    (fun _ => Nat.cast_le.mpr (sendPrice_covers _ le_rfl)))
  obtain ⟨p,C,r⟩ := a.pair b
  refine ⟨p,C,fun z => ⟨(r z).1,?_⟩⟩
  exact_mod_cast (show ((p.run z).2:ℝ) ≤ C*(exitPrice z:ℝ) from (r z).2)

end NR53.Front.Look.ScanEnv
