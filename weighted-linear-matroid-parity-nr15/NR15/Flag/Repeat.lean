import NR15.Flag.WideStep

/-! Compose the fixed-length loop. The physical state of an iteration
is exactly the bare frame. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Station
open NR53 NR53.Branched NR53.Substitute.Pool NR53.Phys NR53.Phys.Uncut
open Consent Finset Renew
variable {F : Type} [Field F] [DecidableEq F] {δ : ℝ} {I : Type*}
  {J : Issuer F} {T : I → Digit.Stage F} {X : I → Digit.Frame F} {H N E B : I → ℕ}

variable (engine : Timeline.Track.Wide.Service J δ (Timeline.Track.Wide.price δ 6) logFactor)
  (d : 0 < δ) (u : ∀ i, Starts (T i) (X i) (H i) (N i) (B i))
include engine d u
local notation "K₀" => (fun i => tickets d (T i) (X i) (H i) (B i))
local notation "A" => (fun i => rate δ (H i) (N i) (K₀ i))
local notation "D" => (fun i => logFactor (200*N i))
local notation "P" => (fun i => source (T i) (X i) (H i))

theorem paid_step (a : ∀ i, 0 < ((T i).read (X i)).live.card) :
    Paced F P (fun i => Digit.bare (step d (T i) (X i) (H i))) A D := by
  apply Paced.split (meter d u) (paid_probe d u a)
  · refine (paid_first d (I:={i // hit d (T i) (X i) false = true}) (fun i => u i.val) (fun i => a i.val)).congr (fun i => ?_)
    rw [step,ite_eq_left i.property]
  · refine (paid_moved engine (I:={i // hit d (T i) (X i) false ≠ true}) (fun i => u i.val) (d:=d)
      (fun i => ⟨(u i.val).trimmed,a i.val,Bool.eq_false_iff.mpr i.property⟩)).congr
        (fun i => ?_)
    rw [step,ite_eq_right i.property]

theorem paid_advance :
    Paced F P (fun i => Digit.bare (advance d (T i) (X i) (H i))) A D := by
  apply Paced.split (meter d u) (paid_test d u)
  · refine (paid_step engine d (I:={i // active (T i) (X i) = true}) (fun i => u i.val)
      (fun i => of_decide_eq_true i.property)).congr (fun i => ?_)
    rw [advance,ite_eq_left i.property]
  · refine Paced.input.fst.snd.congr (fun i => ?_)
    rw [advance,ite_eq_right i.property]
    all_goals rfl

theorem paid_close (p : ∀ i, B i*B i ≤ H i*E i) :
    Paced F P (fun i => Digit.bare (close d (T i) (X i) (H i)))
      (fun i => allowance δ (T i) (H i) (N i) (E i)) D := by
  let f i := fuel (T i) (H i)
  let V i j := drive d (T i) (X i) (H i) j
  let U i j := rate δ (H i) (N i) (tickets d (T i) (V i j) (H i) (B i))
  let s i j := Digit.bare (V i j)
  have z := fun i => (u i).shape
  have w (i j) : Starts (T i) (V i j) (H i) (N i) (B i) := ((u i).path d j).1
  have a (i j) (_ : j < f i) : 1 ≤ U i j :=
    (z i).one d ((w i j).tickets_pos d)
  refine Paced.amortized (s:=s) (budget d z) a 1 (fun i => ?_)
    ((paid_fuel d z).paced _) Paced.input.fst.snd ?_
  · rw [Nat.cast_one,one_mul]
    exact (u i).cost d (p i)
  have g := paid_advance engine d (fun j : Tick f => w j.1 j.2.val)
  refine (((Paced.input.fst.fst.fst.fst.pair Paced.input.snd).pair
     Paced.input.fst.fst.snd).seq g).congr ?_
  intro j
  exact congrArg Digit.bare (step_eq d _ _ _ _).symm

end NR15.Flag.Station

