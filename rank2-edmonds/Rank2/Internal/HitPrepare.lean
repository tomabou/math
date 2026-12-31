import Rank2.Internal.HitRead
import Rank2.Internal.SeatPrepare
import Rank2.Probe.Violation
import Rank2.Probe.Ask

/-! At each small query construct the placement and an actual mask
on that placement before reading the numerical arrays. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Local.Lens.Mask
open Large Large.Flow Layout Layout.Seat Finset
open Internal (Cost)
variable {m q d h k : ℕ} {K : Type} [Field K] [DecidableEq K]
  {R : Route m} {s : Layout m q} {g : Gauge K} {e i j : Line m}
  {W : Wire} {V : Wire} {x : W K} {p : Code W (Flat.Weights m)}

theorem ask_eq (s : Layout m q) (R : Route m) (e : Line m) (f : Square.Routine d q 1)
    (E : Finset (Line m)) :
    ask s (bits s R e) f E = ask s (rule R e) f E := by
  unfold ask inspect measure;rw [read_eq]

theorem end_eq (s : Layout m q) (R : Route m) (e : Line m) (f : Square.Routine d q 1)
    (J : Type) [Fintype J] [Online.Address J] :
    endTest s (bits s R e) f J = endTest s (rule R e) f J := by
  unfold endTest inspect measure;rw [read_eq]

theorem via_eq (s : Layout m q) (R : Route m) (e : Line m) (u : Reach.Tools d q)
    (J : Type) [Fintype J] (j : J) :
    via s (bits s R e) u J j = via s (rule R e) u J j := by
  unfold via point;rw [load_eq]

end Rank2.Local.Lens.Mask

namespace Rank2.Local.Round
open Layout
variable {m q h : ℕ} {S : Area m} {K : Type} [Field K] [DecidableEq K]
  {W : Wire} {L : Type*} {V : L → Wire} {g : Gauge K} {x : W K}
  {R : Route m} {e : Line m}

def staged (q : ℕ) (S : Area m) (R : Route m) (e : Line m) :
    Large.Flow W W (Layout m q × (Line m → Bool)) :=
  (Seat.placeAll (Layout.empty m q) S).bind fun s =>
    (Lens.Mask.limited s R e).map fun θ => (s,θ)

theorem staged_ok (g : Gauge K) (x : W K) (hS : S.card ≤ q) (R : Route m) (e : Line m) :
    Large.Flow.Holds (staged q S R e) (height g) x x
      (pad q S,Lens.Mask.bits (pad q S) R e) (Seat.stipend q) 0 := by
  have ht := Seat.placeAll_ok g x (Layout.empty m q) hS
  exact ht.bind (f:=fun s => (Lens.Mask.limited s R e).map fun θ => (s,θ))
    ((Lens.Mask.limited_ok g x (pad q S) R e).map _)

open Forest

def withRule (q : ℕ) (S : Area m) (R : Route m) (e : Line m)
    (k : Layout m q → (Line m → Bool) → Flow W V) : Flow W V :=
  (takeFlow (staged q S R e)).bind fun p => k p.1 p.2

theorem withRule_ok {k : Layout m q → (Line m → Bool) → Flow W V}
    {P : ∀ i, V i K → ℝ → Prop} (hS : S.card ≤ q)
    (hf : Pays g (k (pad q S) (Lens.Mask.bits (pad q S) R e)) x
      (fun i y t => P i y (Seat.stipend q + t)) h) :
    Pays g (withRule q S R e k) x P h := by
  have ht := Pays.take (P:=fun p y t =>
      p = (pad q S,Lens.Mask.bits (pad q S) R e) ∧ y = x ∧ t = Seat.stipend q)
    (staged_ok g x hS R e) ⟨rfl,rfl,rfl⟩
  apply (ht.weaken (Nat.zero_le _)).bind_same
  rintro _ _ _ ⟨rfl,rfl,rfl⟩
  exact hf

end Rank2.Local.Round
