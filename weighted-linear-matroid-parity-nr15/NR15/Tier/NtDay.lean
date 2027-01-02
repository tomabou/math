import NR15.Tier.NsDay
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
variable {F : Type} [Field F] [DecidableEq F] {ι : Type} {δ : ℝ}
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
open NR15.Stairs.Gangway
variable {xs : ι → Data F} {z : Sheet t} {d₁ : Data F} {zs : ∀ i, Sheet (ts i)}
open NR15.Payments.Plan
variable {us : ι → Port.Data F}

/-- On a day requiring a new search, recover the certified score without
presenting any part of the potential to the algorithm. -/
theorem action_invoice (h : StepWon p a)
    (g : Good a t z d₁) (v : z.ok a.n (a.P (radius t)) a.d) (q : broad t d₁ = true) :
    Score p a t (Row.read d₁.2.2) (march p a t z d₁).2 ∧ (Row.read d₁.2.2).pack = d₁.2.2 := by
  have r := saved_receipt h g v (g.broad_iff.mp q)
  rw [march,ite_eq_left q]
  exact ⟨r.1,r.2.1⟩

theorem paced_takeStep (hp : StepPaid.{0} p a)
    (g : ∀ i, Score p a (ts i) (Row.read (xs i).2.2) (ms i))
    (r : ∀ i, (Row.read (xs i).2.2).pack = (xs i).2.2) :
    Paced F (fun i => Engine.packet (ts i) (xs i))
      (fun i => takeStep p a (ts i) (xs i)) (time a δ ts ms) (depth ts) := by
  let u := fun i => (xs i).2.1
  let s := fun i => Row.read (xs i).2.2
  have h := Paced.input (F:=F) (a:=fun i => Engine.packet (ts i) (xs i))
    (T:=time a δ ts ms) (Q:=depth ts)
  have e := h.fst.snd.snd.snd.congr (d:=fun i => (s i).pack) (fun i => (r i).symm)
  have x := h.fst.snd.snd.fst.pair e
  exact ((h.fst.fst.pair x).pair h.snd).seq (@hp ι ts u s ms g)

theorem paced_march (h : StepWon p a) (hp : StepPaid.{0} p a)
    (g : ∀ i, Good a (ts i) (zs i) (xs i))
    (v : ∀ i, (zs i).ok a.n (a.P (radius (ts i))) a.d) :
    Paced F (fun i => Engine.packet (ts i) (xs i))
      (fun i => (march p a (ts i) (zs i) (xs i)).1.2)
      (fun i => rate (a.payrate δ) (ts i) (march p a (ts i) (zs i) (xs i)).2)
      (depth ts) := by
  let m := fun i => (march p a (ts i) (zs i) (xs i)).2
  let T' := fun i => rate (a.payrate δ) (ts i) (m i)
  have u (i) : Boundary.toll (ts i) ≤ T' i :=
    toll_le p a (Nat.le_add_right _ (m i))
  have b : Budget T' := fun i => (toll_one _).trans (u i)
  have y := Paced.input (F:=F) (a:=fun i => Engine.packet (ts i) (xs i))
    (T:=T') (Q:=depth ts)
  have q := paced_broad u y
  let I := {i : ι // broad (ts i) (xs i) = true}
  have z := fun i : I => action_invoice h (g i.val) (v i.val) i.property
  have x := paced_takeStep hp (ts:=fun i : I => ts i.val) (xs:=fun i => xs i.val)
    (ms:=fun i => m i.val) (fun i => (z i).1) (fun i => (z i).2)
  have w (i : I) : a.allot δ (ts i.val) (m i.val) ≤ T' i.val :=
    a.allot_mono p.pos (Nat.le_add_left _ _)
  have res := Paced.choose (b:=fun i => takeStep p a (ts i) (xs i))
    (d:=xs) b q (x.mono w) (y.fst.snd.pull Subtype.val)
  apply res.congr
  intro i
  dsimp only [march]
  split <;> rfl

end NR15.Route
