import NR53.UncutConsole

/-! Constructing the identity bases and the initial bank of alarms from the supplied raw array. -/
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
include x₄

theorem funds : Budget T := fun i => (x₄ i).one

theorem initial_desk :
    Paid F (fun i => (A₃ i).launch) (fun i => (A₃ i).desk ((A₃ i).pos 0)) T := by
  let X i := (A₃ i).launch
  have y := Fixed.var (F:=F) (X:=Launch F)
  have h := funds x₄
  have f := fixed_site (Fixed.var (F:=F) (X:=Launch F × ℕ)).snd
  have d := fixed_site (F:=F) (X:=Launch F) (Fixed.num 0)
  have l := y.fst.fst.fst.payTab d f X h (fun i => (x₄ i).sizes.1)
  have r := y.fst.fst.snd.payTab d f X h (fun i => (x₄ i).sizes.2.1)
  have b := ((fixed_start y.snd.snd.fst).paid X h).pair (l.pair r)
  simp only [pos,widthAt,zero_mul]
  exact (((Fixed.num 0).pair (.num 0)).paid X h).pair ((y.fst.fst.paid X h).pair b)

theorem prepare_bank :
    Paid F (fun i => (A₃ i).launch) (fun i => initial (A₃ i).start) T := by
  have y := Fixed.var (F:=F) (X:=Launch F)
  refine Relay.starter_cost y.snd.fst.fst.fst (funds x₄) ?_
  intro i
  change ((((A₃ i).top+1:ℕ):ℝ) ≤ T i ∧
    (((A₃ i).start.1.1.1.1.1.1+1:ℕ):ℝ) ≤ T i)
  rw [(x₄ i).sound.axes]
  exact ⟨(x₄ i).depth,(x₄ i).length⟩

theorem initial_row (p : Relay.Scan F) :
    Paid F (fun i => (A₃ i).launch) (fun i => (A₃ i).row p 0) T := by
  have q := (prepare_bank x₄).seq ((boot_paid F _).mono (fun i => (x₄ i).sizes.2.2))
  have u := Fixed.var (F:=F) (X:=Plan × Banks)
  have z := ((u.fst.pair ((Fixed.num 0).pair u.snd)).pair
    ((Fixed.num 0).pair ((Fixed.int 0).pair fixed_nil)))
  exact q.thenFixed z (funds x₄)

end Opening

end Track

end Timeline

end Uncut

end NR53.Phys
