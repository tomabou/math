import NR15.Tier.VjMount
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle.Veil
open Matrix Finset Skew Skew.Hubs Front Phys Wedge Wedge.Spin
open Phys.Reader Phys.Reader.Collect Spin.Deferred Branched Branched.Rescan.Period
open NR15 NR15.Root NR15.Watch NR15.Flag
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n : ℕ} [NeZero n]
  {κ κ' : Replace.Packet F} {i j t : Fin n} {b e k o l r d : ℕ}
  {z y : Cabinet F} {χ : Fin n → Bool} {p q π : Fin n → ℤ}
  {α : Spin.Structure (Fin n)} {γ : Upper (Fin n)}
  {P : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {f : Fin n → Fin n} {X : Set (Fin n)} {μ : Mem Bool}

namespace Prefixes
open Branched.Reduce Branched.Reduce.Peel NR53.Repair.Actual.Middle.Veil.Release
variable {χ₁ : Fin n → Bool} {T : ℕ} {ν : Fin n → Prop} {d₀ : Fin n → ℕ}

open Spin.Fold
variable {xs ys ws : List (Slip F (Fin n))} {a₀ b₀ : Slip F (Fin n)} {η : Replace.Packet F}


theorem after_trim (a : Charted n κ χ z)
    (w : Held n κ η (fun i => depthOf z i - (2*T+2)))
    (d : Cedar.Distinct n κ) (g : Wide n κ) (t : Trace n η κ') :
    Held n κ κ' (limit z T) := by
  obtain ⟨xs,m,s⟩ := t
  have v := safe_from a w d g
  intro k u i x p
  obtain ⟨o,h⟩ := w.limit k u i x p
  have q : Protected n η (limit z T) o := by
    refine ⟨i,by rwa [← h.zone],?_⟩
    rwa [← h.rank _ x]
  obtain ⟨l,r⟩ := v.trim m s h.new q (trans_limit a w.limit h.new q)
  refine ⟨l,u,r.new,h.zone.trans r.zone,h.tip.trans r.tip,h.time.trans r.time,
    h.same.trans r.same,fun j y => (h.rank _ y).trans (r.rank _ ?_)⟩
  rwa [← h.zone]

structure SameBand (κ : Replace.Packet F) (d₀ : Fin n → ℕ) [NeZero n] : Prop where
  common : ∀ k < κ.1, ∀ i ∈ Old.area n κ k, ∀ j ∈ Old.area n κ k,
    mountSlot κ i k ≤ d₀ i → mountSlot κ j k ≤ d₀ j

theorem SameBand.cover {M : ℕ} (b : SameBand κ d₀)
    (x : ∀ k < κ.1, Old.pin n κ k ∈ Old.area n κ k)
    (v : ∀ i : Fin n, Glass.depth κ i.val κ.1 ≤ d₀ i + M*M) :
    Refit.Cover κ d₀ ν M := by
  refine ⟨fun k u _ i y => ?_,v⟩
  have f := b.common k u i y _ (x _ u)
  have g := b.common k u _ (x _ u) i y
  unfold mountSlot at f g
  omega

theorem SameBand.old (a : Charted n κ χ z) : SameBand (n:=n) κ (limit z T) :=
  ⟨fun _ u _ x _ y => in_limit a u x y⟩

theorem SameBand.fresh (a : Charted n κ χ z) (h : Held n κ κ' (limit z T)) :
    SameBand (n:=n) κ' (limit z T) :=
  ⟨fun _ u i x j y p => trans_limit a h u ⟨i,x,p⟩ j y⟩

theorem limit_le (i : Fin n) (z : Cabinet F) (T : ℕ) :
    limit z T i ≤ depthOf z i := Nat.sub_le _ _

theorem depth_cap {M : ℕ} (t : T ≤ M*M) (u : 1 ≤ M) :
    5*T+4 ≤ (4*M)*(4*M) := by
  nlinarith

theorem Pass.covers {M : ℕ} (v : Pass n T z y)
    (a : Charted n κ χ z) (b : Charted n η χ₁ y)
    (w : ∀ i, TrueDepth (piles n z i)) (t : ∀ i, TrueDepth (piles n y i))
    (e : Trace n η κ') (g : Held n κ κ' (limit z T))
    (u : ∀ k < κ'.1, Old.pin n κ' k ∈ Old.area n κ' k)
    (r : T ≤ M*M) (c : 1 ≤ M) :
    Refit.Cover κ (limit z T) ν (4*M) ∧ Refit.Cover κ' (limit z T) ν (4*M) := by
  have p := depth_cap r c
  constructor
  · apply (SameBand.old (T:=T) a).cover a.tape.pivot
    intro i
    rw [← (a.slots i).size]
    change depthOf z i ≤ _
    unfold limit
    omega
  apply (SameBand.fresh a g).cover u
  intro i
  apply (trace_le e i).trans
  rw [← (b.slots i).size]
  exact (v.depth (w i) (t i)).trans (Nat.add_le_add_left p _)

end Prefixes
end NR53.Repair.Actual.Middle.Veil
