import NR53.UncutControlled
import NR53.UncutStartConsole
import NR53.UncutFinalGrid

/-! A single program runs all clock stops without an external schedule or a bound on their number as advice. -/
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

theorem execute (v : ∀ i, Full J (A₃ i)) (d : 0 < δ)
    (e : Relay.Performs p₁ c₀) (h : Direct g₃) :
    Paid F (fun i => (A₃ i).console p₁ g₃ 0)
      (fun i => (A₃ i).console p₁ g₃ (A₃ i).stops)
      (fun i => (A₃ i).balance J p₁ g₃ δ 0) := by
  let c := fun i => leftTime (A₃ i).start
  have q (i) : ClosedAt (A₃ i) (c i) := ⟨(v i).duration,fun _ => (v i).finished⟩
  have p := execute_capped (fun i => (v i).recorded) c q d e h
  have f := Fixed.var (F:=F) (X:=Console F)
  exact ((f.pair f.snd.snd.fst.fst.fst.snd.snd.fst).paid _ (fun _ => balance_one)).seq p

/-! Summing initialization, each of the four metered streams, and the final dense read. All costs are attached to the same finite trajectory. -/
def actual (a : Track F) (J : Issuer F) (p : Relay.Scan F) (g : Device F) (δ : ℝ) :=
  (a.opening:ℝ) + a.beginCost p g + a.balance J p g δ 0 + a.drain δ

def allowance (a : Track F) (J : Issuer F) (g : Device F) (δ : ℝ) (c : ℕ) :=
  (a.opening:ℝ) + 1 + (a.stops:ℝ)*((a.wide+1:ℕ):ℝ) + a.areaCost δ +
    clockFee c a.high a.cols a.window a.stops + issueFee J a.wide a.top a.stops + a.scanBill g

theorem actual_le (d : 0 < δ) (v : Recorded J a₃) (e : Relay.Performs p₁ c₀) (g : Device F) :
    a₃.actual J p₁ g δ ≤ a₃.allowance J g δ c₀ := by
  have x := v.toSound.boards d
  have a := v.toSound.alarms e
  have b := Nat.cast_le (α:=ℝ) |>.mpr (generation v e g)
  have s := Nat.cast_le (α:=ℝ) |>.mpr (scan_total (g₃:=g) v e)
  rw [Nat.cast_sum] at b
  rw [Nat.cast_add,Nat.cast_sum] at s
  unfold actual allowance balance charge drain
  simp only [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,Nat.sub_zero,zero_add] at x ⊢
  linarith only [x,a,b,s]

theorem covers (d : 0 < δ) (v : Recorded J a₃) :
    let t := a₃.actual J p₁ g₃ δ
    Opening a₃ t ∧ (a₃.beginCost p₁ g₃:ℝ) ≤ t ∧
      a₃.balance J p₁ g₃ δ 0 ≤ t ∧ a₃.drain δ ≤ t := by
  have b := balance_one (J:=J) (g₃:=g₃) (a₃:=a₃) (δ:=δ) (p₁:=p₁) (i₀:=0)
  have x := v.toSound.drain_one d
  have m : (0:ℝ) ≤ a₃.opening := Nat.cast_nonneg _
  have u : (0:ℝ) ≤ a₃.beginCost p₁ g₃ := Nat.cast_nonneg _
  dsimp only [actual]
  exact ⟨⟨v.toSound,by linarith⟩,by linarith,by linarith,by linarith⟩

/-! Uniform autonomous computation on a prepared instance. The mathematical history is used only as an index for the proof. -/
def reportAtEnd (a : Track F) := (thin (conclude a.start),a.unload)

theorem through (d : 0 < δ) (v : ∀ i, Full J (A₃ i)) (e : Relay.Performs p₁ c₀)
    (h : Direct g₃) :
    Paid F (fun i => (A₃ i).launch) (fun i => (A₃ i).reportAtEnd)
      (fun i => (A₃ i).allowance J g₃ δ c₀) := by
  let T := fun i => (A₃ i).actual J p₁ g₃ δ
  have a (i : I) := covers (g₃:=g₃) (p₁:=p₁) d (v i).recorded
  have b := Opening.start (fun i => (a i).1) h p₁ (fun i => (a i).2.1)
  have s := b.seq ((execute v d e h).mono (fun i => (a i).2.2.1))
  have q := Paid.input (F:=F) (a:=fun i => (A₃ i).launch) (T:=T)
  have u := q.fst.fst.pair (q.fst.snd.snd.pair s.snd.snd.snd.snd.fst.snd)
  have f := u.seq ((materialize d (fun i => (v i).toSound)).mono (fun i => (a i).2.2.2))
  have y := s.snd.snd.fst.congr (fun i => congrArg thin (v i).complete)
  exact (y.pair f).mono (fun i => actual_le d (v i).recorded e g₃)

end Track
end Timeline
end Uncut

end NR53.Phys
