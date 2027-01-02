import NR15.Tier.NqDay
import NR15.Route.Replant
import NR15.Anchor.SpecialPace
import NR15.Anchor.BoardClose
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
open NR15.Stairs.Gangway
variable {xs : ι → Data F} {z : Sheet t} {d₁ : Data F} {zs : ∀ i, Sheet (ts i)}

def finish (p : Tools F δ) (a : Design) (t : Stage F) (x : Data F) :=
  if x.1 then port p a t (Row.read x.2.2) else x.2.1

theorem finish_hot (p : Tools F δ) (a : Design) (t : Stage F) (u : Port.Data F) (s : Row F) :
    finish p a t (hot u s) = port p a t s := by simp [finish,hot]

theorem Good.ended (p : Tools F δ) (g : Good a t z d₁)
    (valid : z.ok a.n (a.P (radius t)) a.d) (_small : ¬z.wide) :
    Ended t z.view (finish p a t d₁) := by
  rcases g with ⟨u,s,S,K,rfl,rfl,q⟩ | ⟨u,_,rfl,v⟩
  · rw [finish_hot];exact (q.ended p valid.1 valid.2).2
  exact v

theorem Good.leaving (p : Tools F δ) (g : Good a t z d₁)
    (valid : z.ok a.n (a.P (radius t)) a.d) (hold : d₁.1 = true) :
    let s := Row.read d₁.2.2
    s.pack = d₁.2.2 ∧ Leaving p a t s.w s.n s.d s.y s.b := by
  rcases g with ⟨u,s,S,K,rfl,rfl,q⟩ | ⟨u,_,rfl,_⟩
  · simp only [hot,Row.round];exact ⟨trivial,(q.ended p valid.1 valid.2).1⟩
  cases hold

theorem paced_finish (ok : a.Ready δ)
    (g : ∀ i, Good a (ts i) (zs i) (xs i))
    (valid : ∀ i, (zs i).ok a.n (a.P (radius (ts i))) a.d)
    (_small : ∀ i, ¬(zs i).wide) :
    Paced F (fun i => Engine.packet (ts i) (xs i))
      (fun i => finish p a (ts i) (xs i)) (fun i => fullPay a δ (ts i)) (depth ts) := by
  let T' := fun i => fullPay a δ (ts i)
  have b : Budget T' := fun i => (toll_one _).trans
    (toll_le p a (Nat.le_mul_of_pos_right _ (Terrain.positive (ts i))))
  have h := Paced.input (F:=F) (a:=fun i => Engine.packet (ts i) (xs i)) (T:=T') (Q:=depth ts)
  have x := h.fst.snd
  apply Paced.choose (t:=fun i => (xs i).1)
    (b:=fun i => port p a (ts i) (Row.read (xs i).2.2)) (d:=fun i => (xs i).2.1) b x.fst
  · let I := {i // (xs i).1 = true}
    let ss := fun i : I => Row.read (xs i.val).2.2
    have q := fun i : I => (g i.val).leaving p (valid i.val) i.property
    have y := h.pull (fun i : I => i.val)
    have w := y.fst.snd.snd.snd.congr (d:=fun i => (ss i).pack) (fun i => (q i).1.symm)
    exact ((y.fst.fst.pair w).pair y.snd).seq
      (paced_leave (p:=p) (ts:=fun i : I => ts i.val) (ss:=ss) ok (fun i => (q i).2))
  exact x.snd.fst.pull Subtype.val

end NR15.Route
