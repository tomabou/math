import FastLDMI.TS2.Output.Initial

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global Global.Finder Global.Badge
noncomputable section
namespace Output

open Physical
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {P : Input V K} {L M J : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C S : Finset V} {D : V → Prop} {h i j : V} {φ : V → K} {l : ℤ} {mode : Bool}
    {a n m r : ℕ} {d : Fin a → V} {e : Fin n → V} {γ : V → Fin a}
    {X Y : Info V K} {z y z₀ : State a K}

open Atlas
open Pulse (ref read put tab roll bind_val bind_time ref_val ref_time tab_val tab_le roll_le roll_val
  test test_val test_time)
variable [DecidableEq K]

variable {ρ : Fin n → Fin a} {k : Fin n}

variable {E : ℕ} {o : Local.Desk K} {p : Physical.Place a n m}

open Small Isle Moves
variable {Q R : Queue a K}

open Pulse (fill fill_val fill_time cell cell_val cell_time mask mask_val mask_le)
open Compress
variable {t : Twig V K} {s : Store V K} {v : Axis V}
    {N T w : ℕ} {u : V ≃ Fin a}

structure Target (o : Local.Desk K) (mode : Bool) (E : ℕ)
    (F : State a K → Prop) (Q : Queue a K) : Prop where
  mass : Clock.mass Q ≤ Volume.count a
  final : ∃ y, F y ∧ Run o mode E Q (zero a K) y

def operate (o : Local.Desk K) (mode : Bool) (N : ℕ) (Q : Queue a K) := do
  let x ← init a K
  let n ← Rates.Scalar.levels N
  Clock.execute o.bank (Moves.op o mode) n Q x

theorem bill_le (u : Clock.mass Q ≤ Volume.count a) (N E T : ℕ) :
    300*(a+1)^2 + 1 + (50*(Rates.depth N+1)+1+
      (13+12*Clock.mass Q+Clock.bill (Rates.depth N) T (Clock.mass Q)+Moves.fee E (Clock.mass Q))) ≤
      Volume.run N a E T := by
  have b : Clock.bill (Rates.depth N) T (Clock.mass Q) ≤
      Clock.bill (Rates.depth N) T (Volume.count a) := Nat.mul_le_mul_left _ u
  have c : Moves.fee E (Clock.mass Q) ≤ Moves.fee E (Volume.count a) := Nat.mul_le_mul_left _ u
  unfold Volume.run
  have z : 0 < (a+1)^2 := by positivity
  omega

theorem operate_ok (p : 0 < N) (b : 0 < a) (h : a ≤ 12*N)
    (k : Rates.Budget o mode N a E T) {F : State a K → Prop} (u : Target o mode E F Q) :
    (operate o mode N Q).Ensures F (Volume.run N a E T) := by
  obtain ⟨y,r,j⟩ := u.final
  have a₀ := init_ok a K
  have n := Rates.Scalar.levels_spec p
  have w : Q.length ≤ 2^Rates.depth N := by
    have t := u.mass.trans (Volume.short b h)
    have t' := Clock.size Q
    omega
  have t := Clock.execute_ok k.clock j rfl (u.mass.trans (Volume.small b h)) w
  unfold operate
  apply Pulse.Ensures.mono
  · apply Pulse.fixed a₀.1 a₀.2
    apply Pulse.fixed n.1 n.2
    exact t.post (by rintro _ rfl;exact r)
  exact bill_le u.mass N E T

end Output

end
end FastLDMI.TS2
