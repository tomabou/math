import NR15.Route.Pace
import NR53.WideLabPackParts
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Route

open NR53 NR53.Snapshot NR53.Branched NR53.Forest NR15.Digit NR15.Flag NR15.Flag.Tail NR15.Mid
open NR15.Tier.Study (span radius radius_bound)
open Finset NR15.Stairs NR15.Root.Cargo NR15.Tune NR15.Terrain NR15.Ride
open NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested
open NR53.Phase NR53.Substitute.Pool NR15.Boundary NR15.Anchor NR15.Payments
open NR15.Tenure NR15.Ages NR15.Spine
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {δ : ℝ}
  {t : Stage F} {n d q k j i l m w e : ℕ} {a : Design} {p : Tools F δ}
  {V W : t.Snapshot} {X Y Z K J : Selection t.pairs} {S₀ : Selection t.rows}
  {b : Port.Book F} {h : Pitch} {c : Mem ℕ} {y : Bunch F} {u : Port.Data F}
local notation "R" => radius t
local notation "P" => a.P (radius t)
local notation "H" => a.H (radius t)
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000

variable {s r : Row F}
local notation "λ₀" => pitch a t s.w s.d
local notation "V₀" => shadow t s.b K
local notation "X₀" => (Port.view t s.b).chosen
local notation "S₁" => (Port.view t s.b).live
local notation "z₀" => history t s K
local notation "J₀" => index a t s
local notation "B₀" => bid a t s.w

open NR15.Root.Solo NR15.Root.Solo.Relaunch NR15.Stairs.Gangway
variable {ts : ι → Stage F} {ss rs : ι → Row F} {ms js : ι → ℕ} {bs : ι → Port.Book F}
  {os : ι → Direct.Storage F} {cs : ι → Mem ℕ} {ys : ι → Bunch F}
  {A₀ A₁ : Type} {x : ι → A₀} {v : ι → A₁} {T : ι → ℝ} {Q : ι → ℕ}

open NR53.Wedge.Spin.Deferred.Ledger

theorem chosen_size (n : ℕ) (f : Mem Bool) :
    (enumerate f n).1 = (NR53.Substitute.Pool.chosen n f).card := by
  have p : Pack.marks n f = (NR53.Substitute.Pool.chosen n f).image Fin.val := by
    ext i
    rw [Pack.marks,mem_filter,mem_range,mem_image]
    constructor
    · rintro ⟨l,m⟩
      exact ⟨⟨i,l⟩,chosen_iff.mpr m,rfl⟩
    rintro ⟨j,z,rfl⟩
    exact ⟨j.isLt,chosen_iff.mp z⟩
  exact (Pack.parts_count n f).trans (by rw [p,card_image_of_injective _ Fin.val_injective])

theorem paced_mask_size {ns : ι → ℕ} {f : ι → Mem Bool} (n : Paced F x ns T Q)
    (m : Paced F x f T Q) (b : Budget T) (l : ∀ i, (ns i:ℝ) ≤ T i) :
    Paced F x (fun i => (NR53.Substitute.Pool.chosen (ns i) (f i)).card) T Q :=
  ((n.pair m).thenPaid (Fixed.enumerate (Fixed.left (F:=F) (Y:=Mem Bool))
    (Fixed.left.snd.get Fixed.right) _ b l).fst).congr (fun _ => chosen_size _ _)

theorem paced_live (h : Paced F x (inputs ts ss) T Q) (z : ∀ i, Boundary.toll (ts i) ≤ T i) :
    Paced F x (fun i => (Port.view (ts i) (ss i).b).live.card) T Q :=
  paced_mask_size (ns:=fun i => (ts i).rows) (f:=fun i => (ss i).b.1.2)
    h.fst.fst.fst.fst.fst h.fst.snd.snd.snd.snd.snd.snd.snd.fst.snd
    (fun i => (toll_one _).trans (z i)) (fun i => (toll_rows _).trans (z i))

end NR15.Route
