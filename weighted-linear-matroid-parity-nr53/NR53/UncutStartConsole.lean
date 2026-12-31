import NR53.UncutConsole
import NR53.UncutPowerOn

/-! Scalar dimensions and branch lengths, logarithmic parameter and initial axis priorities. -/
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
open Windows.Pending (fixed_start)
open Held (fixed_site)
namespace Opening
variable (x₄ : ∀ i, Opening (A₃ i) (T i))

section

include x₄

theorem settings :
    Paid F (fun i => (A₃ i).launch) (fun i => (A₃ i).options) T := by
  have h : Budget T := fun i => (x₄ i).one
  let X := fun i => (A₃ i).launch
  have y := Fixed.var (F:=F) (X:=Launch F)
  have w := y.fst.snd.fst
  have l := y.fst.snd.snd
  have z := y.snd.fst.fst.fst.fst.fst.fst
  have m := z.snd.inc (.num 1)
  have v := w.pair ((Fixed.num 2).times l)
  have a := (m.inc ((Fixed.num 3).times (w.inc (.num 1)))).pair l
  have g := m.pair z.fst
  have q := (w.asInt.paid X h).seq (paid_log F (fun i => (A₃ i).wide) h (fun i =>
    (Nat.cast_le.mpr (Nat.le_of_lt_succ (Nat.log_lt_self _ (Nat.succ_ne_zero _)))).trans (x₄ i).length))
  have b := pay_order (A₃:=A₃) h
  exact (v.paid X h).pair ((a.paid X h).pair ((q.pair b).pair (g.paid X h)))

end

/-! Initial board, clock, and observation. All preprocessing and the first call to the scanner are included. -/
section

include x₄

theorem first_input (p : Relay.Scan F) :
    Paid F (fun i => (A₃ i).launch) (fun i => firstArgs ((A₃ i).film p)) T := by
  have y := (Paid.input (F:=F) (a:=fun i => (A₃ i).launch) (T:=T)).snd.fst
  have q := (y.pair (initial_desk x₄).snd).seq
    (read_dock (funds x₄) (fun i => by
      rw [(x₄ i).sound.axes]
      exact (x₄ i).width))
  have b := settings x₄
  exact ((q.pair b.snd.snd.fst.fst).pair b.fst.snd).pair b.fst.fst

theorem start (h : Direct g₃) (p : Relay.Scan F)
    (v : ∀ i, ((A₃ i).beginCost p g₃:ℝ) ≤ T i) :
    Paid F (fun i => (A₃ i).launch) (fun i => (A₃ i).console p g₃ 0) T := by
  have e (i : I) := first_direct (p₁:=p) (a₃:=A₃ i) h
  have w := ((first_input x₄ p).seq (available g₃.first (fun i =>
    (Nat.cast_le.mpr (e i).2).trans (v i)))).congr (fun i => (e i).1)
  have q := Fixed.var (F:=F) (X:=Launch F)
  let X := fun i => (A₃ i).launch
  have r := (Fixed.int (F:=F) (X:=Launch F) 0).empty
  have l := (r.pair r).paid X (funds x₄)
  exact (settings x₄).pair (((Fixed.num 0).paid X (funds x₄)).pair
    ((q.snd.fst.paid X (funds x₄)).pair (l.pair ((initial_desk x₄).pair
      ((initial_row x₄ p).pair w)))))

end

end Opening
end Track
end Timeline
end Uncut

end NR53.Phys
