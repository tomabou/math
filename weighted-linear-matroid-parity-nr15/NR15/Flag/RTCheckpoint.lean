import NR15.Flag.RTTransfer
import NR15.Tier.XdOutput

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.RT
open NR15.Radius NR15.Height NR15.Tier.Track
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Old
open Matrix Finset Skew Wedge Phys Front Classical
variable {F Y : Type} [Field F] {n : ℕ} {i j s : Fin n}
  {o b k m : ℕ} {K C D J : Matrix (Fin n) (Fin n) F}
  {W M N : (Fin n → F) →ₗ[F] (Fin n → F)}
  {color : Fin n → Bool} {v x : Fin n → F} {P d : Fin n → ℤ}
variable {u : Route F n Y}
open Wedge.Spin Phys.Reader Branched Phys.Reader.Collect.ByOwner
variable {X : Type} [Fintype X] {τ : Reprice.Task X n} {a : ℕ} [DecidableEq F]
  {π p σ : Fin n → ℤ} {κ : Replace.Packet F} {β : Spin.Structure (Fin n)}
  {z : Cabinet F} {T : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r : Bool} {root : Fin n → Fin n}
variable [NeZero n] {y : Refill.File F} {L : Set (Fin n)} {l : ℤ}
  {H₀ : Form F (Fin n → F)} {labels : Mem ℕ} {fees : Mem ℤ}

variable {α γ : Spin.Structure (Fin n)} {T' : FamilyOut F (Fin n)}
  {B₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {π' p' σ' : Fin n → ℤ} {chk : Check F (Fin n)} {Y₀ : Set (Fin n)}
  {F₀ : Form F (Fin n → F)} {G : Matrix (Fin n) (Fin n) F}


variable {Z Z' : List (Fin n)} {init : Fin n → ℤ} {cuts : Postorder.Split.Table}
  {S : Finset (Fin n)}
local notation "r₀" => Old.replay τ y H₀
local notation "c₀" => rowBits n (Refill.File.rows y)

open NR15.Small.Screen.Dual.Forecast.Sprint
open Postorder.Split
variable {vs : Refill.Fast.Ranges}

theorem paid_at (a₀ : Old.Source τ y r α π p init J C W)
    (c : Old.Scene τ y r α p init J C W vs.1 H₀)
    (w : Segment r₀ c₀ o b s) (r₁ : o+b ≤ y.count)
    (v : Signal (Recording.label τ) S π H₀ r₀ o)
    (g : ∀ i, init i ≤ π i + 8)
    (u : ChildrenAt τ ((r₀).owner (o+b)) y.rows κ β ((r₀).contact (o+b))
      G M ((r₀).basis (o+b)) π' p' ((r₀).price (o+b)) c₀) :
    ∃ Q : List (Fin n), ∃ i ∈ Q, (∀ j ∈ Q, j ∈ S ∧ j ∈ (r₀).zone o) ∧
      Bounded (path (orderTag n κ) Q 0 κ.1) (levels (orderTag n κ) i)
        (40*S.card+4) := by
  obtain ⟨γ,T,A₀,h⟩ := take_prior a₀ (show o+1 ≤ y.count by have := w.positive; omega) H₀
  obtain ⟨Z,pick,ne,f,re⟩ := issued h w c.raw v
  have f₀ := (Edge.projected a₀ c r₁ u).book
  obtain ⟨T',B₀,H,z,_,_,_,_,q⟩ := f₀.saved
  have b₀ := h.tape.clean.built
  obtain ⟨Y,r',e⟩ := carry_pick b₀ pick h.pairs (Phys.Reader.binary τ)
    z.clean.built f₀.pairs f₀.full
  obtain ⟨i,u₀⟩ := List.exists_mem_of_ne_nil _ ne
  have i₀ : i ∈ Y := e.mem_iff.mp u₀
  refine ⟨Y,i,i₀,fun j m => f j (e.mem_iff.mpr m),?_⟩
  have y₀ : (forestForm H B₀).C (term F Z.reverse) = H₀.C (term F Z.reverse) := by
    apply OnAxes.form_eq (Spin.term_in (L:=(r₀).zone o)
      (fun i d => (f i (List.mem_reverse.mp d)).2))
    intro i e j z
    have y₀ : ∀ i ∈ (r₀).zone o, (r₀).first o b i < b := by
      intro i v
      have r := (w.in_zone (k:=0) w.positive).mp v
      have := w.positive
      omega
    change physical (forestForm H B₀) i j = physical H₀ i j
    rw [q, onChildren_same ((w.class_iff le_rfl).mpr (.inr ⟨y₀ i e,y₀ j z⟩)), c.raw]
  rw [← y₀] at re
  apply (responded f₀ q re u.price u.link r' e i₀).grow
  have e₁ : weight init Z = weight π' Y := (equal_weight a₀.toll u.toll pick
    (Actual.paired b₀ h.pairs)).trans (e.map π').sum_eq
  have z₁ : Z.length ≤ S.card := by
    rw [← List.toFinset_card_of_nodup (b₀.distinct pick)]
    exact card_le_card (fun i d => (f i (List.mem_toFinset.mp d)).1)
  have := change_weight g Z
  omega


end NR15.Flag.RT
