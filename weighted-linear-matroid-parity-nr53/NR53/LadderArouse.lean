import NR53.LadderFlush
import NR53.ReserveArouse

/-! One earliest contact starts a previously inactive part. Its increase in credit pays for activation and the extra stack entry. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front
open Finset Matrix Skew Skew.Hubs Wedge Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s r : Fin n → ℤ} {h h' : Fin n → Pile F} {j : Fin n} {L : Set (Fin n)}
  {a t : ℕ}
variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {E : R.Resolution} {P : H → FamilyOut F (Fin n)}
  {B : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
variable [DecidableEq F] {x : Cabinet F}
namespace Look
variable (w : Look R x P)
include w
variable {i : Fin n} {y z : Fin n → F}

open Skew.Hubs.EndTime Wedge.Ladder
variable {k : w.guide.Heads} {ρ : Fin n → ℕ} {N : ℕ}
  {Z : Fin n → Finset w.peel.Free} {Q : Finset w.peel.Free}

variable {A A' : Posted F (Fin n)} {l : Fin n} {m : ℕ}

open Skew.Hubs.Delayed
variable {u v : Delayed.Desk F w.peel.Tops (Fin n)}
  {M : Table F w.peel.Tops (Fin n)} {σ : Fin n → ℕ}
variable {V : w.afterHubs.Resolution} (g : Ranked w.guide ρ) (s₀ : w.Timetable ρ Z)
variable {b : ℕ}
open Alarm Reserve
variable {π : Alarm.Plan} {d : Alarm.Record} {q q' : Reserve.Index}
  {τ β : ℕ} {z₀ z₁ : Office F}
variable {s₁ s₂ s₃ : Reserve.Station F}
open Stages Phys Phys.Bands Activity
variable {cmd : Reserve.Action} {b' r₀ : ℕ}
variable {d₁ d₂ d₃ : Ids} {β' : ℕ}
variable {zₐ z_b z_c : Reserve.Queue F} {pₐ : Reserve.Policy F}
  {B₀ : Bins} {Y₀ : Mem Bool} {t₀ : ℕ}

def Entry (L : Set (Fin n)) (u : Delayed.Desk F w.peel.Tops (Fin n))
    (i : Fin n) (t : ℕ) (z : Fin n → F) :=
  i ∈ L ∧ ¬w.fixedOld i ∧ ¬(u.M (w.afterHubs.ofAxis i)).live ∧
    First w.afterData u.L u.order i t z

theorem arouse_at (q : w.Account d β L u zₐ b V) (e : w.Entry L u i t z) :
    w.Account d β L (u.wakeAt w.afterHubs i t z) (arouse zₐ i.val t) (b+1) V ∧
    1 + stock n x β (arouse zₐ i.val t) + spentSoFar n x β zₐ.1 u.L b ≤
      stock n x β zₐ + spentSoFar n x β (arouse zₐ i.val t).1 u.L (b+1) := by
  obtain ⟨l,f,m,r⟩ := e
  have h := w.activated q.toBuffer q.good l f m r
  have a : Delayed.Move w.afterHubs L w.fixedOld u (u.wakeAt w.afterHubs i t z) :=
    .wake l f m r
  refine ⟨⟨⟨h.result,?_⟩,q.good.follow a,?_⟩,?_⟩
  · have p := Released.woken m q.good.frame.toSheet zₐ.2.1 t z
    have o : Pending w.afterHubs u.M (openSet L u.L) (zₐ.2.1,zₐ.2.2) := q.pending
    simp only [arouse,room,q.state.writes.data.hub]
    exact o.follows p (Set.Subset.refl _)
  · have l := q.good.drop a
    have s := q.bound
    omega
  · have s := Nat.mul_le_mul_left (Reserve.overhead β) h.paid
    rw [Nat.mul_add,Nat.mul_one] at s
    rw [stock,reserve_arouse]
    change 1 + (stock n x β zₐ + (β+1)) + spentSoFar n x β zₐ.1 u.L b ≤ _
    simp only [spentSoFar,stock,Reserve.overhead,arouse,enable,Delayed.Desk.wakeAt] at s ⊢
    omega

end Look
end NR53.Front
