import NR53.MassMeterPay
import NR53.UncutLedger

/-! Compiled execution of one issued request. Its only persistent data are the current frame and the preceding interval number. The request itself is an input, with no access to the rest of the trace. -/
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

abbrev Desk (F : Type) := (ℕ × ℕ) × Held.Frame F
def desk (a : Track F) (j : ℕ) : Desk F :=
  ((bulks a.tape j,Held.Online.prior (fetch F) a.history j),a.panel j)

abbrev BoardOne (F : Type) := (ℕ × Command F) × Desk F
def delivery (a : Track F) (i : ℕ) : BoardOne F :=
  ((a.window,a.tape i),a.desk i)

theorem accepts (x : a₃.Sound) (l : i₀ < a₃.pos a₃.stops) :
    Admits (a₃.panel i₀) (metered a₃.tape i₀) := by
  have u := x.valid.admits l
  rw [message] at u
  exact u

theorem board_one (d : 0 < δ) (x : ∀ i, (A₃ i).Sound)
    (u : ∀ i, j₃ i < (A₃ i).pos (A₃ i).stops) :
    Paid F (fun i => (A₃ i).delivery (j₃ i))
      (fun i => (A₃ i).desk (j₃ i+1)) (fun i => (A₃ i).cell δ (j₃ i)) := by
  let y := fun i => (A₃ i).delivery (j₃ i)
  let T := fun i => (A₃ i).cell δ (j₃ i)
  have c : Budget T := fun _ => one_price
  have p := Fixed.var (F:=F) (X:=BoardOne F)
  have v₁ := fixed_retag p.snd.fst.fst p.fst.snd
  have v₂ := fixed_afterCount p.snd.fst.fst p.fst.snd
  have a := Held.Online.issue_paid (x:=y) d p.snd.snd p.fst.fst p.snd.fst.snd v₁
    (fun i => (x i).valid.stored (i:=j₃ i) (u i).le)
    (fun i => accepts (x i) (u i))
    (fun i => (x i).valid.full (i:=j₃ i) (u i).le ((x i).valid.stored (u i).le))
  have h := a.mono (U:=T) (fun i => Pilot.actual_charge
    (x:=(A₃ i).history) (i:=j₃ i) (c:=1) (δ:=δ))
  have v := Windows.Pending.fixed_stamp p.fst.fst (fixed_marker v₁)
  apply (((v₂.pair v).paid y c).pair h.snd).congr
  intro i
  refine Prod.ext (Prod.ext (count_next (A₃ i).tape (j₃ i)).symm
    (Pilot.next_stamp (x:=(A₃ i).history) (i:=j₃ i))) ?_
  have z := congrArg Prod.snd (Pilot.delivery (x:=(A₃ i).history) (x i).valid (u i))
  exact z

/-! Execute all commands in one of the two segments with a bounded loop. Reading the next command, the loop guard and the update are charged. -/
abbrev Segment (F : Type) := (ℕ × ℕ) × Tape F × Desk F

def batch (a : Track F) (start : ℕ) (Q : Tape F) : Segment F :=
  ((a.length,a.window),Q,a.desk start)

theorem board_loop (d : 0 < δ) (x : ∀ i, (A₃ i).Sound)
    (u : ∀ i, j₃ i + (A₃ i).length ≤ (A₃ i).pos (A₃ i).stops)
    (p : ∀ i, ∀ j < (A₃ i).length, (A₃ i).tape (j₃ i + j) = q₃ i j) :
    Paid F (fun i => (A₃ i).batch (j₃ i) (q₃ i))
      (fun i => (A₃ i).desk (j₃ i+(A₃ i).length))
      (fun i => partSum ((A₃ i).cell δ) (j₃ i) (A₃ i).length) := by
  let T := fun i => partSum ((A₃ i).cell δ) (j₃ i) (A₃ i).length
  have t : Budget T := fun i => positive_sum _ _ _ _ (A₃ i).positive (u i) (fun _ _ => one_price)
  let m := fun i => (A₃ i).length
  let K := Tick m
  let w := fun i j => (A₃ i).cell δ (j₃ i+j)
  apply Paid.amortized (n:=m) (s:=fun i j => (A₃ i).desk (j₃ i+j)) (U:=w) t
    (fun _ _ _ => one_price) 1 (fun i => by rw [Nat.cast_one,one_mul];exact le_rfl)
    Paid.input.fst.fst Paid.input.snd.snd
  let Y := fun i : K => (((A₃ i.1).batch (j₃ i.1) (q₃ i.1),i.2.val),
    (A₃ i.1).desk (j₃ i.1+i.2.val))
  have q := Fixed.var (F:=F) (X:=(Segment F × ℕ) × Desk F)
  have b := (q.fst.fst.fst.snd.pair (q.fst.fst.snd.fst.get q.fst.snd)).pair q.snd
  have a : Budget (fun i : K => w i.1 i.2.val) := fun _ => one_price
  have e := (b.paid Y a).congr (f:=fun i => (A₃ i.1).delivery (j₃ i.1+i.2.val)) (by
    intro i;unfold delivery;rw [p _ _ i.2.isLt];rfl)
  have l (i : K) : j₃ i.1+i.2.val < (A₃ i.1).pos (A₃ i.1).stops :=
    (Nat.add_lt_add_left i.2.isLt _).trans_le (u i.1)
  exact e.seq ((board_one d (fun i : K => x i.1) l).congr (fun i =>
    congrArg (A₃ i.1).desk (Nat.add_assoc _ _ _)))

end Track
end Timeline
end Uncut

end NR53.Phys
