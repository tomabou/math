import NR53.HarrierStill
import NR53.TernSeries

/-! The post-test branch either advances the single time origin, or invokes the detailed scanner once and selects its continuation and edit witnesses. -/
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
variable {ok₉ : Bool} {s₉ : Shears F} {H₉ : ℕ}

abbrev Updated (F : Type) := Continuation F × Shears F × Reserve.Shelf
abbrev Decision (F : Type) := ScanJob F × Bool × Shears F

def unchangedResult (q : Decision F) : Updated F :=
  (resumeQuiet q.1.2.2 q.1.2.1.2.2.1,q.2.2,Reserve.blank)

theorem fixed_unchangedResult (F : Type) [Field F] [DecidableEq F] :
    Fixed F (unchangedResult (F:=F)) :=
  (fixed_resumeQuiet Fixed.left.snd.snd Fixed.left.snd.fst.snd.snd.fst).pair
    (Fixed.right.snd.pair Reserve.fixed_blank)

def selectResult (F : Type) : Code F (ControlOut F) (Updated F) :=
  (recover F).pair
    (.pair (.seq .fst (.seq .fst (.seq .fst (.seq .fst (.seq .fst (.seq .fst .snd))))))
      (.seq .fst (.seq .fst (.seq .fst (.seq .fst (.seq .snd (.seq .snd .fst)))))))

theorem selectResult_run (o : ControlOut F) :
    (selectResult F).run o = ((extractNext o,nextShear o,revision o),0) := by
  simp only [selectResult,Code.run,recover_run,zero_add]
  rfl

def fullResult (p : Detailed F) (q : ScanJob F) :=
  let r := p.code.run q
  ((extractNext r.1,nextShear r.1,revision r.1),r.2)

def ChoiceRun (p : Detailed F) (v : Code F (Decision F) (Updated F)) (b : ℕ) :=
  ∀ q : Decision F, let r := v.run q
  if q.2.1 then r.1 = unchangedResult q ∧ r.2 ≤ b
  else r = ((fullResult p q.1).1,1+(fullResult p q.1).2)

theorem choice_program (p : Detailed F) :
    ∃ (v : Code F (Decision F) (Updated F)) (b : ℕ), ChoiceRun p v b := by
  obtain ⟨n,c,t⟩ := fixed_unchangedResult F
  refine ⟨Code.branch (.seq .snd .fst) c
    (.seq .fst (.seq p.code (selectResult F))),n+1,?_⟩
  intro q
  simp only [Code.run,selectResult_run,fullResult,zero_add,add_zero]
  cases q.2.1 <;> simp [(t q).1]
  exact (Nat.add_comm ..).le.trans (Nat.add_le_add_right (t q).2 _)

/-! One charged transition preserves the continuation invariant, reports all changes, and pays for updating the common records in both branches. -/
section
variable {p : Detailed F} {v₉ : Code F (Decision F) (Updated F)}

structure Renewal (w : Look R x P) (y : Look w.peel.hubs (hopBack x) w.peel.parts)
    (J dim steps : ℕ) (base : Mem ℕ) (a : Updated F) (ρ : Fin n → ℕ) (S : Finset ℕ)
    (cost : ℕ) : Prop where
  next : Carries y J base ρ S a.1
  slots : slotSafe J steps n a.1
  factors : ShearsFor y a.2.1
  changes : Reports w y a.2.2
  account : a.2.2.1.1 + 1 + extraBudget y (unitPrice n J dim) ≤
    extraBudget w (unitPrice n J dim) + cost

set_option maxHeartbeats 1800000 in
include y in
theorem ChoiceRun.advance (g : ChoiceRun p v₉ H₉)
    (a : Carries w level₀ base₀ ρ₀ T₀ v₇) (z : Scheduled w dim₀ al)
    (e : w.Conforms base₀) (b : slotSafe level₀ (steps₀+1) n v₇)
    (o : Along w x₀ D₆) (h : n ≤ 2^level₀)
    (u : ok₉ = true → Unchanged x n ∧ ShearsFor y s₉) :
    let r := v₉.run ((scheme n level₀ dim₀ x₀ D₆ base₀,al,v₇),ok₉,s₉)
    let fee := Selective.price x n level₀ dim₀ al.2.1.1 ok₉
    ∃ ρ S, Renewal w y level₀ dim₀ steps₀ base₀ r.1 ρ S fee ∧
      r.2 + p.scanner.reserveAt y level₀ dim₀ ρ S ≤
      p.scanner.reserveAt w level₀ dim₀ ρ₀ T₀ + (p.K+H₉+1)*fee := by
  let job : ScanJob F := (scheme n level₀ dim₀ x₀ D₆ base₀,al,v₇)
  have d := g (job,ok₉,s₉)
  dsimp only at d ⊢
  by_cases k : ok₉ = true
  · rw [ite_eq_left k] at d
    obtain ⟨t,q⟩ := u k
    have s := t.still y
    rw [d.1,Selective.price,ite_eq_left k,Nat.mul_one]
    have r := quiet_reserve (level₀:=level₀) (dim₀:=dim₀) (ρ₀:=ρ₀) (T₀:=T₀)
      y p.scanner s o.present
    have j := d.2
    have m : unchangedResult (job,ok₉,s₉) =
        (resumeQuiet v₇ (elapsed x),s₉,Reserve.blank) := by
      unfold unchangedResult
      dsimp only [job]
      rw [z.delay]
    rw [m]
    refine ⟨ρ₀,T₀,⟨a.quiet y s,quiet_slots b,q,t.reports y,?_⟩,?_⟩
    · change 0 + 1 + _ ≤ _
      have l := quiet_extra y o.present (unitPrice n level₀ dim₀)
      omega
    exact (Nat.add_comm _ _).le.trans (Nat.add_le_add r (j.trans
      ((Nat.le_add_left H₉ p.K).trans (Nat.le_succ _))))
  rw [ite_eq_right k] at d
  rw [d,Selective.price,ite_eq_right k]
  obtain ⟨⟨v,S,c,f,w₁,_⟩,r,l,_,_,w₂⟩ := p.advance a z e b o h y
  refine ⟨_,S,⟨c,f,l,r,w₂⟩,?_⟩
  change 1 + (p.code.run job).2 + _ ≤ _
  have m := updateCost_pos x n level₀ dim₀ al.2.1.1
  unfold Scanner.reserveAt Detailed.scanner
  dsimp only at w₁ ⊢
  rw [Nat.add_mul,Nat.add_mul,one_mul]
  unfold job
  omega

end

end NR53.Front.Look.ScanEnv
