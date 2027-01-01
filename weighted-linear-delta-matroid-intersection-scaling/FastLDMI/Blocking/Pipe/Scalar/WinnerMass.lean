import FastLDMI.Blocking.Pipe.Scalar.LayerMass

/-! The accepted root inherits a global bound from the scratch space for all lower layers. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
noncomputable section
variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {T S L H U V : Finset I} {F Z : Finset X} {A B : I → I → K}
    {i k : I} {a b e : X} {x y : I → K} {φ ψ : I → I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X}
    {c : Machine I X}

variable [Fintype I] [Fintype X]
    {P Q R J B₁ B₂ : Type} {m n t u : ℕ}
    {f : P → Q} {g : P → R} {h : P → J}


open MM (Result)

open Control
namespace RestorePlan
variable {δ : ℕ} {ρ : I → K} {aPlan : Plan I K} {M P₀ P₁ : Finset I}

variable {D : Type} {bids : List (Bid D I K)} {request : Bid D I K}

theorem replies_mass (rs : List (Reply I K))
    (h : (applyReplies T φ bids rs).selected = some (request,aPlan)) :
    words aPlan ≤ mass rs := by
  induction bids generalizing rs φ with
  | nil => simp [applyReplies] at h
  | cons q qs ih =>
    cases rs with
    | nil => simp [applyReplies] at h
    | cons r rs =>
      cases r with
      | loss W =>
        simp only [applyReplies] at h
        exact (ih rs h).trans (by simp)
      | win p =>
        simp only [applyReplies,Option.some.injEq,Prod.mk.injEq] at h
        simp only [mass_cons,debt,h.2]
        omega

theorem selected_mass {w : Zone I X K} {hs : List (Finset I)}
    {data : List (BidEvent I X K D) × Dossier I X K} {r : Resolution D I K}
    (z : Reconstructed w hs bids data r) (h : r.selected = some (request,aPlan)) :
    words aPlan ≤ 2*data.2.weight := by
  obtain ⟨rs,u,rfl⟩ := z
  exact (replies_mass _ h).trans ((fill_mass _ _).trans (unrolled_mass u))

variable {width depth cap : ℕ} {mode : Bool} {loads : List Census} {bill : Spool.Bill I}
    {out : Bank.Schedule (D₀:=D) o A S L φ width depth cap} {hit : Hit D I K}

theorem winner_mass (g : Guide A S L) (v : Palette A S L φ)
    (w : Fintype.card I ≤ width * depth)
    (n : 2 * Fintype.card I + 2 * bids.length + depth ≤ cap)
    (y : Bank.Period o A S L φ width depth cap bids out)
    (t : Timed mode (Bank.machine o φ cap) A S L (Bank.list _ cap) (Bank.ports _ cap)
        cap (Bank.rows (L \ S) width depth) (Bank.stampAt _ cap) bids out loads bill)
    (p : out.winner = some hit) : words hit.plan ≤ 2*bill.ticks := by
  have r := Bank.program_valid (o:=o) (cap:=cap) g v w
  have l : 2*Fintype.card I+2*bids.length+(Bank.rows (L \ S) width depth).length ≤ cap := by
    rw [Bank.rows_length];exact n
  have st := Bank.stamps (n:=Fintype.card I) (cap:=cap) (n₀:=bids.length) (by omega)
  obtain ⟨u,_,b,h,_⟩ := replay_correct (zone o A S L φ cap mode) r v Bank.sockets st l y t
  have e : (reportEnding out).selected = some (hit.request,hit.plan) := by
    simp [reportEnding,p]
  exact (selected_mass b e).trans (Nat.mul_le_mul_left _ (Nat.le_of_add_left_le h))

end RestorePlan

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
