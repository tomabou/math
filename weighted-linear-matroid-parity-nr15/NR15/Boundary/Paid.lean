import NR15.Boundary.Charge
import NR15.Boundary.All
import NR15.Boundary.Shrink
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Boundary


open NR53 NR53.Snapshot NR53.Branched NR53.Forest NR15.Digit NR15.Flag NR15.Flag.Tail NR15.Mid
open NR15.Tier.Study (span radius radius_bound)
open Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {δ : ℝ}
  {t : Stage F} {n d q k j f m h : ℕ} {u : Port.Data F} {x : Digit.Frame F}
  {V W : t.Snapshot} {X Y : Selection t.pairs} {S₀ : Selection t.rows}

open NR53.Phys NR53.Phys.Uncut
variable {T : I → Stage F} {X₀ : I → Digit.Frame F}
  (p : 0 < δ) (g : ∀ i, Station.Waiting p (T i) (X₀ i) (span (T i)))
  (l : ∀ i, ((T i).read (X₀ i)).live.card ≤ n*radius (T i))
  (w : ∀ i, Station.wide (T i) (X₀ i) = true)

local notation "M₁" => fun i => Station.movedFrame (T i) (X₀ i) (radius (T i))
local notation "R" => fun i => Engine.src (T i) (X₀ i)
local notation "A" => fun i => feeAt δ n (T i)
local notation "D" => fun i => delay (T i)

include p g w
theorem paid_first :
    Paced F R (fun i => Digit.bare ((M₁) i)) A D := by
  obtain ⟨j⟩ := issuer F
  obtain ⟨u⟩ := Timeline.Track.Wide.numerical j p
  exact Station.paid_large u g (fun i => square (T i))
    (fun i => permitted n (T i)) (fun i => permitted n (T i)) w

include l
theorem paid_next :
    Paced F R (fun i => Digit.bare (short p (T i) (X₀ i))) A D := by
  let m := M₁
  have src := Paced.input (F:=F) (a:=R) (T:=A) (Q:=D)
  have b : Budget A :=
    Station.rate_budget p (fun i => square (T i)) (fun i => permitted n (T i))
  have e := (src.fst.fst.pair (paid_first (n:=n) p g w)).pair
    (src.thenFixed (show Fixed F (fun _ => true) from .bit true) b)
  have u := Station.paid_finish_all (M:=fun _ : I => true) (T:=T) (X:=m) p
    (fun i => (g i).after (radius_bound _).1 (radius_bound _).2.2)
    (fun i => square (T i)) (fun i => permitted n (T i))
    (fun i => (g i).active)
    (fun i => (l i).trans (Nat.mul_le_mul_right _ (Nat.le_succ _)))
    (fun i _ => permitted n (T i))
  refine (e.seq u).congr (fun i => ?_)
  unfold short Station.moved
  rw [w i]
  <;> rfl

theorem paid_short :
    Paced F R (fun i => Digit.bare (short p (T i) (X₀ i)))
      (fun i => budget δ 6 0 0 (T i)) (fun i => (T i).limit 1) :=
  higher_reserve ((paid_next p g l w).grow (credit n) (fun i => price_le δ n (T i)))
    72001 (fun i => lag_le (T i))


end NR15.Boundary
