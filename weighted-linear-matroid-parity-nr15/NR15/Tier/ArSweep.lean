import NR15.Tier.ArAction
import NR15.Tier.SaMotion
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Hull
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill NR15.Spur
open NR53.Postorder NR53.Postorder.Split NR53.Contacts.Remap
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b c k l a t q s u v r z x y : ℕ} [NeZero n]
  {i j : Fin n} {V : Fin n → F} {A B K W G : Matrix (Fin n) (Fin n) F}
  {κ : Replace.Packet F} {μ : Fin n → Prop}
  {α : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ} {r₀ : Bool}
  {T : FamilyOut F (Fin n)} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {m : Mem Bool} {Z : List (Fin n)} {D : Postorder.Split.Table} {p₀ : Mem ℕ}
  {ι : Type*} {S : ι → ℝ} {δ : ℝ}
local notation "Γ" => orderTag n κ
local notation "zone" => Old.area n κ
local notation "tip" => Old.pin n κ
local notation "fin" => Runs.tip D
local notation "stamp" => level n κ
local notation "markedAt" => Reel.flagged κ μ
local notation "wt" => lengthAt (Γ)
local notation "costOf" => beginAt (Γ)
local notation "price0" => localAt (Γ) P

variable {L : Layers}
local notation "src" => block L
local notation "lo₀" => start L
local notation "hi₀" => stop L

local notation "φ" => compact n κ L p₀
local notation "Λ" => orderTag n (compact n κ L p₀)
local notation "place" => Old.area n (compact n κ L p₀)
local notation "ax" => Old.pin n (compact n κ L p₀)
local notation "u₁" => Old.delta n κ
local notation "u₂" => Old.delta n (compact n κ L p₀)
local notation "slot" => lengthAt (orderTag n (compact n κ L p₀))
local notation "begin₀" => beginAt (orderTag n (compact n κ L p₀))


open NR15.Filtered

theorem match_series {X : Type} [Monoid X] {f g : ℕ → X} (e : ∀ i < b, f i = g i) :
    series f b = series g b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [series_step,series_step,ih (fun i h => e i (Nat.lt_succ_of_lt h)),e _ (Nat.lt_succ_self _)]

namespace Layered
variable (z₀ : Layered κ D μ q L) (h : Given n d N H Q κ D p₀ μ m)
include z₀ h

theorem batch (w : k < L.1) :
    chain (Reel.step n κ) (fun t => ActiveAt κ μ q t ∧ indexOf L t = k) κ.1 =
    Reel.step n (φ) k := by
  have p (t : ℕ) (e : t < κ.1) (a : ActiveAt κ μ q t ∧ indexOf L t = k) :
      tip t = tip (hi₀ k) :=
    let g := (z₀.interval h w e).mp a
    z₀.pin h w g.1 g.2
  have y (t : ℕ) (e : t < κ.1) (a : ActiveAt κ μ q t ∧ indexOf L t = k) :
      u₁ t (tip (hi₀ k)) = 0 := by
    rw [← p t e a]
    exact (h.proper e).diag
  rw [constant_prod (fun t => ActiveAt κ μ q t ∧ indexOf L t = k) _ p y,z₀.vector h w,Reel.step,pivot w]

theorem compressed :
    chain (Reel.step n κ) (ActiveAt κ μ q) κ.1 = Shoal.charged (φ) μ := by
  have b (t : ℕ) (e : t < κ.1) (a : ActiveAt κ μ q t) :
      indexOf L t < L.1 ∧ lo₀ (indexOf L t) ≤ t ∧ t ≤ hi₀ (indexOf L t) := by
    obtain ⟨k,w,u,v⟩ := z₀.covers h e a
    rw [z₀.found h w u v]
    exact ⟨w,u,v⟩
  have comm (i j : ℕ) (a : i < j) (u : j < κ.1) (f : ActiveAt κ μ q i) (g : ActiveAt κ μ q j)
      (v : indexOf L j < indexOf L i) : Commute (Reel.step n κ i) (Reel.step n κ j) := by
    have t := b i (a.trans u) f
    exact False.elim ((z₀.ordered h v t.1).not_ge ((t.2.1.trans a.le).trans (b j u g).2.2))
  rw [packets comm (n:=L.1) (fun i e f => (b i e f).1),Shoal.charged,Reel.marked]
  simp only [Nat.zero_add]
  refine (match_series (b:=L.1) (g:=Reel.step n (φ)) (fun i u => z₀.batch h u)).trans ?_
  exact Filtered.same fun i u => iff_of_true trivial (z₀.chosen h u)

end Layered

def bandPacket (n : ℕ) (κ : Replace.Packet F) (D : Postorder.Split.Table)
    (p₀ : Mem ℕ) (m : Mem Bool) (q : ℕ) :=
  compact n κ (layers n κ D m q) p₀

theorem Given.ordered_product (h : Given n d N H Q κ D p₀ μ m) :
    Shoal.charged κ μ =
    series (fun q => Shoal.charged (bandPacket n κ D p₀ m q) μ) (logFactor n + 1) := by
  change Reel.marked κ μ 0 κ.1 = _
  rw [Reel.marked]
  simp only [Nat.zero_add]
  rw [packets (g:=level n κ) (n:=logFactor n+1) (b:=fun _ _ _ => level_lt)]
  · exact match_series (fun q _ => (h.layers_ok q).compressed h)
  intro i j a b _ _ e
  rcases h.ordered.monotone _ _ a b with r|r
  · exact False.elim (e.not_ge (level_mono r))
  exact (h.ordered.localAt _ (a.trans b)).comm (h.ordered.localAt _ b) r.symm

end NR15.Hull

