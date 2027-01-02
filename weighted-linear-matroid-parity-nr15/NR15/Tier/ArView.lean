import NR15.Tier.ArEdges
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


def rowTime (n : ℕ) [NeZero n] (κ : Replace.Packet F) (L : Layers)
    (P : Fin n → ℤ) (k : ℕ) (i : Fin n) :=
  if i = Old.pin n κ (stop L k) then beginAt (orderTag n κ) (start L k)
  else localAt (orderTag n κ) P (stop L k) i +
    beginAt (orderTag n κ) (stop L k) - beginAt (orderTag n κ) (start L k)

local notation "minute" => rowTime n κ L P

namespace Layered
variable (z₀ : Layered κ D μ q L) (h : Given n d N H Q κ D p₀ μ m)
include z₀ h

theorem stamp_eq (w : k < L.1) (x : lo₀ k ≤ s) (y : s ≤ t) (f : t ≤ hi₀ k)
    (r : i ≠ tip (hi₀ k)) (j : i ∈ zone s) :
    price0 t i + costOf t = price0 s i + costOf s := by
  induction t,y using Nat.le_induction with
  | base => rfl
  | succ t v ih =>
    have g := ih (by omega)
    have p := z₀.fee_step h w (x.trans v) f
    have b := (Nat.lt_of_succ_le f).trans (z₀.bound h w)
    have u : (Γ).zone t i := (z₀.intervals h w x v (by omega)).2 j
    have q : ((Γ).flags t).1 ≠ ((Γ).axes i).val := by
      change point κ t ≠ i.val
      rw [h.axis b,(z₀.intervals h w (x.trans v) (Nat.le_of_succ_le f) le_rfl).1]
      exact fun e => r (Fin.ext e.symm)
    rw [Height.local_step (show t < (Γ).count from b) u,ite_eq_right q] at g
    omega

theorem entry_time (w : k < L.1) (p : Kept (Γ).Known true 0 α π P σ T E)
    (a₀ : κ.1 = α.nodes) (g : i ∈ zone (lo₀ k)) :
    minute k i = price0 (lo₀ k) i := by
  have u := z₀.nonempty _ w
  rw [rowTime]
  split
  next a =>
    rw [a,← (z₀.intervals h w le_rfl u le_rfl).1]
    exact (Given.price p a₀ (u.trans_lt (z₀.bound h w))).1
  next a =>
    rw [z₀.stamp_eq (P:=P) h w le_rfl u le_rfl a g]
    omega

theorem watch (p : Kept (Γ).Known true 0 α π P σ T E) (a₀ : κ.1 = α.nodes) :
    Spur.Window n (φ) (rowTime n κ L P) := by
  have y₀ := window p a₀
  constructor
  · intro k l e i b r
    obtain ⟨_,_,a,c,_⟩ := id e
    change k < l at a
    change l < L.1 at c
    have y := a.trans c
    change i ∈ place k at b
    rw [mask y] at b
    have rn : (κ.2.1.2 (hi₀ k)).1 ≠ i.val := by
      rw [header y] at r
      exact r
    have r₁ : i ≠ tip (hi₀ k) := by
      intro d
      exact rn ((h.axis (z₀.bound h y)).trans (congrArg Fin.val d.symm))
    obtain ⟨u,w⟩ := y₀.forward _ _ (z₀.raw_link h e) i b rn
    refine ⟨?_,?_⟩
    · change i ∈ place l
      rw [mask c]
      exact (z₀.intervals h c le_rfl (z₀.nonempty _ c) le_rfl).2 u
    rw [z₀.entry_time h c p a₀ u,span y,rowTime,ite_eq_right r₁,w]
    ring
  intro k w i e
  change k < L.1 at w
  change i ∈ place k ∧ _
  rw [mask w,start_fee w]
  by_cases r₁ : i = tip (hi₀ k)
  · refine ⟨by rw [r₁];exact (h.proper (z₀.bound h w)).pivot,?_⟩
    have r := z₀.span_pos h w
    rw [rowTime,ite_eq_left r₁]
    omega
  have r : u₂ k i ≠ 0 := by
    rw [Old.delta,pivot w]
    simpa [offset,Skew.axis,Ne.symm r₁] using e
  obtain ⟨l,t,g⟩ := z₀.present h w r
  have y := t.trans_lt (z₀.bound h w)
  have c : (Γ).col (address n L p₀ k i.val) i ≠ 0 := by
    have c' := g.trans_ne r
    rw [Old.delta,(z₀.intervals h w l t le_rfl).1] at c'
    simpa [offset,Skew.axis,Ne.symm r₁] using c'
  obtain ⟨x,a,b⟩ := y₀.hit _ y i c
  have j := (z₀.intervals h w l t le_rfl).2 x
  have f := z₀.mono_fee h w le_rfl l t
  have l₁ : costOf (address n L p₀ k i.val) + wt (address n L p₀ k i.val) ≤
      costOf (hi₀ k) + wt (hi₀ k) := by
    rcases t.eq_or_lt with t|t
    · rw [t]
    have u := z₀.fee_step h w l t
    have v : costOf (address n L p₀ k i.val + 1) ≤ costOf (hi₀ k) := z₀.mono_fee h w (l.trans (Nat.le_succ _)) t le_rfl
    have p₀ := h.span_pos (z₀.bound h w)
    omega
  refine ⟨j,?_⟩
  rw [rowTime,ite_eq_right r₁,z₀.stamp_eq (P:=P) h w l t le_rfl r₁ x,span w]
  omega

end Layered
end NR15.Hull

