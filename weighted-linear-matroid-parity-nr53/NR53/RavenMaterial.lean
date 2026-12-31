import NR53.HarrierCharge
import NR53.EntryReadTrace
import NR53.OspreyBatch

/-! Compile the full decision and correction extraction into one program. Its input contains only data held at the current event. -/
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
open Phys.Uncut.Timeline
variable {a₄ : Track F} {ι₄ : Issuer F} {π₄ : Alarm.Relay.Scan F} {g₄ : Device F}
  {U₄ H₄ : Type} [Fintype U₄] {D₄ : Family F (Fin a₄.wide) U₄} {R₄ : Hubs D₄ H₄}
  {P₄ : H₄ → FamilyOut F (Fin a₄.wide)} {w₄ : Look R₄ (a₄.states j) P₄}
  {ρ₄ : Fin a₄.wide → ℕ}
variable {ξ₆ : Spot F} {δ₉ : ℕ}

def InBounds (q : Spot F) (cap : ℕ) :=
  Held.Stored q.2.1 cap ∧ q.1.1.1.2 < q.2.1.1.1 ∧ q.1.1.1.1 < q.2.1.1.2 ∧
    q.1.1.1.2 ≤ q.1.1.1.1

def Attempts (p : Code F (Spot F × ℕ) (Bool × Shears F)) (C : ℕ) :=
  ∀ q : Spot F × ℕ, ∀ cap, InBounds q.1 cap →
    (p.run q).1 = attempt q ∧ (p.run q).2 ≤ C * spotCost q.1 cap

theorem attempt_program (F : Type) [Field F] [DecidableEq F] :
    ∃ (p : Code F (Spot F × ℕ) (Bool × Shears F)) (C : ℕ), Attempts p C := by
  let A := {z : (Spot F × ℕ) × ℕ // InBounds z.1.1 z.2}
  let x := fun z : A => z.val.1
  let T := fun z : A => (spotCost z.val.1.1 z.val.2:ℝ)
  have h : Budget T := Budget.of_nat (fun z => Stream.bill_one ..)
  have l (i : A) : (((x i).1.2.2.1+(x i).1.2.2.1:ℕ):ℝ) ≤ T i := by
    apply Nat.cast_le.mpr
    unfold spotCost Stream.bill
    apply LE.le.trans _ (Nat.le_mul_of_pos_right _ (show 0 < _+1+_ by omega))
    dsimp only [x,Stream.count]
    omega
  have v := check_cost (fun z : A => z.val.1.1) (fun z => z.val.2)
    (fun z => z.property.1) (fun z => z.property.2.1)
    (fun z => z.property.2.2.1) (fun z => z.property.2.2.2)
  obtain ⟨p,C,f⟩ := pay_attempt x h l (Paid.input.fst.seq v)
  refine ⟨p,C,fun q cap d => ?_⟩
  obtain ⟨t,g⟩ := f ⟨(q,cap),d⟩
  exact ⟨t,by exact_mod_cast (show ((p.run q).2:ℝ) ≤ C*(spotCost q.1 cap:ℝ) from g)⟩

/-! Every true intermediate board is in bounds for the spot reader and displays the drive needed by the correction proof. -/
theorem physical_attempt (p : a₄.Sound) (t : j < a₄.stops) (v : Continuation F)
    (d : Alarm.Record) :
    InBounds (spot (a₄.states j) v (a₄.during j) d) a₄.capacity ∧
      Between (armed (a₄.states j)) (Held.view (a₄.during j)) := by
  obtain ⟨s,b⟩ := Contacts.material p t
  refine ⟨⟨s,?_,?_,?_⟩,b⟩
  · have r : (a₄.during j).1.1 = a₄.high := congrArg Prod.fst Held.Online.live_dim
    change (a₄.states j).1.1.1.1.1.2 < (a₄.during j).1.1
    rw [p.top_at,r]
    have := p.fit.rows
    omega
  · have r : (a₄.during j).1.2 = a₄.cols := congrArg Prod.snd Held.Online.live_dim
    change (a₄.states j).1.1.1.1.1.1 < (a₄.during j).1.2
    rw [p.length_at,r]
    exact p.fit.cols
  change (a₄.states j).1.1.1.1.1.2 ≤ (a₄.states j).1.1.1.1.1.1
  rw [p.top_at,p.length_at]
  exact p.fit.sub

end NR53.Front.Look.ScanEnv
