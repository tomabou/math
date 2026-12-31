import NR53.UncutFund
import NR53.HeldIssueBase

/-! The terminal rectangular product is explicit. Its price is the terminal expense of this same pending board. -/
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

def unload (a : Track F) := emit a.high a.cols a.window (a.frame a.stops)

def drain (a : Track F) (δ : ℝ) := terminal δ (fetch F) a.history 1

def media (a : Track F) :=
  ((a.high,a.cols),a.window,a.frame a.stops)

theorem Sound.drain_one (v : a₃.Sound) (d : 0 < δ) : 1 ≤ a₃.drain δ :=
  (v.valid.ready le_rfl).budget d.le

open Windows.Pending (Ready)

abbrev Payload (F : Type) := (ℕ × ℕ) × ℕ × Held.Frame F

theorem release' (d : 0 < δ) (x : I → Payload F)
    (v : ∀ i, Ready (x i).1.1 (x i).1.2 (x i).2.1 (2*1) (x i).2.2.2.1) :
    Paid F x (fun i => emit (x i).1.1 (x i).1.2 (x i).2.1 (x i).2.2)
      (fun i => Windows.Pending.expense δ (x i).1.1 (x i).1.2 (x i).2.1 (2*1)
        (Windows.Pending.mass (x i).2.2.2.1)) := by
  exact emit_paid (x:=x) (n₁:=fun z => z.1.1) (p₁:=fun z => z.1.2)
    (s₁:=fun z => z.2.1) (f:=fun z => z.2.2) (cs:=fun _ => 2*1) d
    Fixed.right.snd Fixed.left.fst Fixed.left.snd Fixed.right.fst v

theorem Sound.ready_end (v : a₃.Sound) :
    Ready a₃.high a₃.cols a₃.window (2*1) (a₃.frame a₃.stops).2.1 := by
  simpa only [frame,panel,history,Mass.replay] using v.valid.ready le_rfl

theorem drain_formula (a : Track F) (d : ℝ) :
    a.drain d = Windows.Pending.expense d a.high a.cols a.window (2*1) (Windows.Pending.mass (a.frame a.stops).2.1) := by
  simp only [drain,terminal,frame,panel,history,Mass.replay]

theorem materialize (d : 0 < δ) (v : ∀ i, (A₃ i).Sound) :
    Paid F (fun i => (A₃ i).media) (fun i => (A₃ i).unload)
      (fun i => (A₃ i).drain δ) := by
  simp only [media,unload,drain_formula]
  have b := release' d (fun i => (A₃ i).media) (fun i => (v i).ready_end)
  simp only [media] at b
  exact b

theorem Sound.read_end (v : a₃.Sound) {i j : ℕ} (l : i < a₃.high) (r : j < a₃.cols) :
    a₃.unload i j = values a₃.tape a₃.grid (a₃.pos a₃.stops) i j := by
  have c : (a₃.frame a₃.stops).1 = (a₃.high,a₃.cols) := live_dim
  have b := (v.valid.preserve le_rfl).2
  rw [fetch_values] at b
  have l' : i < (a₃.frame a₃.stops).1.1 := by rw [c];exact l
  have r' : j < (a₃.frame a₃.stops).1.2 := by rw [c];exact r
  exact (emit_eq c (v.valid.stored le_rfl) (v.valid.ready le_rfl) l r).trans (b i l' j r')

end Track

end Timeline

end Uncut

end NR53.Phys
