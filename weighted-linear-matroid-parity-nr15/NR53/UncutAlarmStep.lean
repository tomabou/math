import NR53.UncutLedger
import NR53.RelayBatchCost

/-! The only inputs of an alarm block are two dimensions, the preceding cache and current block, the board at the midpoint and the preceding clock state. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys
open Finset Matrix Skew Skew.Hubs Front Wedge Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s r : Fin n → ℤ} {h h' : Fin n → Pile F} {j i k : Fin n} {L G : Set (Fin n)}
  {a b root : Fin n → Fin n} {A B C : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
  {u v : Fin n → Fin n → F} {x y : Fin n → F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}
variable {U H : Type} {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)}
  {o : H → Prop} {t : ℕ}
variable [Fintype U] {E : R.Resolution}
variable [DecidableEq F] {z : Cabinet F} {f : Grid F} {b₀ m : ℕ}
namespace Uncut
open Front.Look
variable {v₀ : Held.Frame F} {b₁ : Pocket F} {w : Look R z P}
  {X : Type} {j₀ : ℕ}
open Held.Online Held.Online.Sweep
variable {d e : Held.Offset F} {α : Fin n → Fin n} {g₀ : Fin n → F}
  {v₁ : Held.Frame F} {r₀ : Tops F} {t₀ : ℕ}
open Held.Online.Flex
variable {p₀ u₀ : Mem ℕ} {g₁ : Mem Bool}
open Bands
variable {β : Fin n → Fin n} {slot : Mem ℕ}
open Held.Online.Flex.Mass
open Stages
open Windows.Pending (span)
variable {J : Issuer F} {Q S : Tape F} {l k₀ fee : ℕ}
variable {a₀ : Batch R z P} {i₀ i₁ : ℕ} {q q' : Command F} {g : Mem Bool}
variable {K₀ N₀ T₀ s₀ : ℕ}
open Alarm.Pilot (fetch message)
variable {δ : ℝ}
namespace Timeline
open Alarm
variable {p₁ : Alarm.Relay.Scan F} {c₀ : ℕ}
namespace Track
variable {a₃ : Track F}
variable {g₃ : Device F}
variable {I : Type*} {A₃ : I → Track F} {j₃ k₃ : I → ℕ} {q₃ : I → Tape F} {T : I → ℝ}

abbrev AlarmInput (F : Type) :=
  (ℕ × ℕ) × (Relay.Cache × Relay.Block) × Held.Frame F × Relay.State

def alarmInput (a : Track F) (p : Relay.Scan F) (i : ℕ) : AlarmInput F :=
  let u := dial a.start
  ((Alarm.rows u,Alarm.cols u),
    (heldAt a.start i,Relay.blockOf (stageAt a.start i)),a.during i,a.row p i)

def doJob (a : Track F) (p : Relay.Scan F) (j : ℕ) :=
  Relay.job p (initial a.start) (signals a.start) a.snapshots j

theorem single_job (e : Relay.Performs p₁ c₀) (x : ∀ i, (A₃ i).Sound)
    (l : ∀ i, j₃ i < (A₃ i).calls) :
    Paid F (fun i => (A₃ i).doJob p₁ (j₃ i))
      (fun i => (A₃ i).journal p₁ (j₃ i+1)) (fun i => (A₃ i).bill p₁ (j₃ i)) := by
  have g (i) :
      Sized ((A₃ i).doJob p₁ (j₃ i)).1.1 ∧
      Alarm.Fits ((A₃ i).doJob p₁ (j₃ i)).1.1
        (Relay.tariff ((A₃ i).doJob p₁ (j₃ i)).1.1 (A₃ i).capacity:ℝ) := by
    obtain ⟨_,y,_⟩ := (x i).clocks.account e (l i).le
    exact ⟨y.size,y.fits⟩
  exact (Relay.serve_paid (a₁:=fun i => (A₃ i).doJob p₁ (j₃ i))
    (w₁:=fun i => (A₃ i).capacity) p₁ (fun i => (g i).1) (fun i => (g i).2)).congr
    (fun i => Relay.record_step.symm)

abbrev AlarmOne (F : Type) := (AlarmInput F × ℕ) × Relay.State

def task (x : AlarmOne F) : Relay.Job F :=
  let u := x.1.1
  (x.2.1,Relay.issue u.1.1 u.1.2 x.1.2 u.2.1.1 u.2.1.2,u.2.2.1)

theorem task_fixed : Fixed F (task (F:=F)) := by
  have z := Fixed.var (F:=F) (X:=AlarmOne F)
  have y := z.fst.fst
  exact z.snd.fst.pair ((Relay.issue_fixed y.fst.fst y.fst.snd z.fst.snd
    y.snd.fst.fst y.snd.fst.snd).pair y.snd.snd.fst)

theorem task_eq (h : i₁ < period a₃.start) :
    task ((a₃.alarmInput p₁ i₀,i₁),a₃.journal p₁ (count a₃.start i₀+i₁)) =
      a₃.doJob p₁ (count a₃.start i₀+i₁) := by
  rw [doJob,Relay.job,(at_tick h).1]
  unfold snapshots
  rw [phase_eq h];rfl

/-! One clock run with one update per velocity entry followed by the actual query. No interval of integer times is enumerated. -/
theorem alarm_loop (e : Relay.Performs p₁ c₀) (x : ∀ i, (A₃ i).Sound)
    (u : ∀ i, j₃ i < (A₃ i).stops) :
    Paid F (fun i => (A₃ i).alarmInput p₁ (j₃ i))
      (fun i => (A₃ i).row p₁ (j₃ i+1))
      (fun i => (A₃ i).alarmCost p₁ (j₃ i)) := by
  let X := fun i => (A₃ i).alarmInput p₁ (j₃ i)
  let h := fun i => count (A₃ i).start (j₃ i)
  let m := fun i => period (A₃ i).start
  let U := fun i j => (A₃ i).bill p₁ (h i+j)
  let s := fun i j => (A₃ i).journal p₁ (h i+j)
  let T := fun i => (A₃ i).alarmCost p₁ (j₃ i)
  have c : Budget T := fun i => alarm_one (u i)
  have r := Fixed.var (F:=F) (X:=AlarmInput F)
  have a : Paid F X m T :=
    ((r.fst.fst.inc r.fst.snd).inc (Fixed.num 1)).paid X c
  have b : Paid F X (fun i => s i (m i)) T := by
    apply Paid.amortized (s:=s) (U:=U) c (fun _ _ _ => Relay.fee_one ..) 1
      (fun _ => by rw [Nat.cast_one,one_mul];exact le_rfl) a Paid.input.snd.snd.snd
    let W := fun i : Tick m => ((X i.1,i.2.val),s i.1 i.2.val)
    have t : Budget (fun i : Tick m => U i.1 i.2.val) := fun _ => Relay.fee_one ..
    have k := (task_fixed.paid W t).congr
      (f:=fun i => (A₃ i.1).doJob p₁ (h i.1+i.2.val)) (fun i => task_eq i.2.isLt)
    have l (i : Tick m) : h i.1+i.2.val < (A₃ i.1).calls :=
      (Nat.add_lt_add_left i.2.isLt _).trans_le (in_alarm (u i.1))
    exact k.seq ((single_job e (fun i : Tick m => x i.1) l).congr (fun i =>
      congrArg ((A₃ i.1).journal p₁) (Nat.add_assoc _ _ _)))
  exact b.congr (fun i => congrArg ((A₃ i).journal p₁) count_succ.symm)

end Track
end Timeline
end Uncut

end NR53.Phys
