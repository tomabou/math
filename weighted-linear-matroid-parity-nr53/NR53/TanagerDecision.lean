import NR53.RavenMaterial
import NR53.DunlinProgress

/-! Pay the sparse check on every internal event. Its actual returned bit controls whether the detailed scanner runs. -/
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
variable {p₆ : Detailed F} {u₈ : Updated F} {v₉ : Code F (Decision F) (Updated F)}
  {B₈ : Code F (Spot F × ℕ) (Bool × Shears F)} {t₀ : ℕ} {b₉ : Bool}

abbrev ActIn (F : Type) := ScanJob F × Spot F × ℕ
abbrev ActOut (F : Type) := Bool × Updated F

def ActCode (p : Code F (Spot F × ℕ) (Bool × Shears F))
    (v : Code F (Decision F) (Updated F)) : Code F (ActIn F) (ActOut F) :=
  (Code.fst.pair (.seq .snd p)).seq ((Code.snd.seq .fst).pair v)

def actAt (plan : ScanPlan) (al : Alert F) (s : Continuation F)
    (x : Cabinet F) (f : Held.Frame F) : ActIn F :=
  ((plan,al,s),spot x s f al.2.1,Alarm.deadline (armed x))

def debitAt (x : Cabinet F) (n J dim : ℕ) (d : Alarm.Record) (b : Bool) :=
  Selective.price x n J dim d.1 b

def penalty (b : Bool) : ℕ := if b then 0 else 1

structure Acted (w : Look R x P) (y : Look w.peel.hubs (hopBack x) w.peel.parts)
    (J dim steps : ℕ) (base : Mem ℕ) (d : Alarm.Record) (r : ActOut F)
    (ρ : Fin n → ℕ) (S : Finset ℕ) : Prop where
  good : Renewal w y J dim steps base r.2 ρ S (debitAt x n J dim d r.1)
  fast : r.1 = true → Unchanged x n
  loss : penalty r.1 + y.pulseBase ≤ w.pulseBase

include y in
theorem act_valid (a : Carries w level₀ base₀ ρ₀ T₀ v₇) (z : Scheduled w dim₀ al)
    (e : w.Conforms base₀) (b : slotSafe level₀ (steps₀+1) n v₇)
    (o : Along w x₀ D₆) (h : n ≤ 2^level₀)
    (u : Between (armed x) (Held.view ζ₇)) (l : elapsed x < leftTime x)
    (g : ChoiceRun p₆ v₉ C) (f : Attempts B₈ k)
    (d : InBounds (spot x v₇ ζ₇ al.2.1) dim₀) :
    let r := (ActCode B₈ v₉).run
      (actAt (scheme n level₀ dim₀ x₀ D₆ base₀) al v₇ x ζ₇)
    ∃ ρ S, Acted w y level₀ dim₀ steps₀ base₀ al.2.1 r.1 ρ S ∧
      r.2 + p₆.scanner.reserveAt y level₀ dim₀ ρ S ≤
        p₆.scanner.reserveAt w level₀ dim₀ ρ₀ T₀ +
        (p₆.K+C+1)*debitAt x n level₀ dim₀ al.2.1 r.1.1 +
        k*Stream.bill n dim₀ al.2.1 := by
  let s := spot x v₇ ζ₇ al.2.1
  let arg := (s,Alarm.deadline (armed x))
  obtain ⟨r,t⟩ := f arg dim₀ d
  obtain ⟨π,q⟩ := z.events
  have hh : (attempt arg).1 = true → Unchanged x n ∧ ShearsFor y (attempt arg).2 :=
    fast_read y a u l q
  obtain ⟨ρ,S,v,m⟩ := g.advance y a z e b o h hh
  have j : (B₈.run arg).2 ≤ k*Stream.bill n dim₀ al.2.1 := by
    rw [← w.state.root.data.length]
    exact t
  simp only [ActCode,Code.run,actAt,zero_add,← show arg =
    (spot x v₇ ζ₇ al.2.1,Alarm.deadline (armed x)) from rfl,r]
  refine ⟨ρ,S,⟨v,fun p => (hh p).1,trial_charge y a u l q⟩,?_⟩
  unfold debitAt
  rw [Nat.add_assoc,Nat.add_comm (B₈.run arg).2]
  exact Nat.add_le_add m j

end NR53.Front.Look.ScanEnv
