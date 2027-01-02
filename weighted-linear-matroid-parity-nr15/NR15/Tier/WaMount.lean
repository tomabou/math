import NR15.Tier.VzMount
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

open Phys.Bands

variable {T : ℕ} {δ r₀ : Fin n → ℕ}

open Spin.Deferred.Nested
variable {J K : Matrix (Fin n) (Fin n) F} {M : (Fin n → F) →ₗ[F] (Fin n → F)}
  {root : Fin n → Fin n}

open Branched.Reduce Branched.Reduce.Peel Branched.Rescan NR53.Repair.Actual.Forest

open NR53.Repair.Actual.Middle.Veil.Release
variable {m : Menu n} {τ : Account n} {φ g : Fin n → Fin n}
  {X₀ H₀ L : Set (Fin n)} {Y : Set (Fin n)} {side : Fin n → Bool}

variable {ν : Fin n → Prop} {χ' : Fin n → Bool}

variable {x : Tableau F}

open NR15.Cedar
variable {P' : FamilyOut F (Fin n)} {B₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {π' : Fin n → ℤ} {I : Set ℕ}

open NR15.Radius NR53.Branched.Refill NR53.Branched.Rescan.Renew
open NR15.Small.Screen.Dual.Terminal NR15.Small.Screen.Dual.Forecast.Sprint
variable {h W r₁ p₁ : ℕ} {Λ : Selection r₁} {a₀ : Layout p₁ Λ n} {V : Grid F}
  {C D : Matrix (Fin n) (Fin n) F} {labels mates : Mem ℕ} {inc : Mem ℤ}
  {b₀ : Review.Data F}


open Prefixes
variable {w : Review.Data F} {solver : Sparse.Input F → Sparse.Stage F}
  {β : Spin.Structure (Fin n)} {G D₀ D₁ : Matrix (Fin n) (Fin n) F}
  {B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)} {O : Form F (Fin n → F)}
  {out : Raise.Done F} {file : Refill.File F} {z' : Cabinet F}

open NR15.Filtered
namespace Pieces
variable {η : Replace.Packet F} {pin : Fin n → Fin n} {G₀ : Fin n → FamilyOut F (Fin n)}


structure RegionMap (n : ℕ) [NeZero n] (κ η : Replace.Packet F)
    (z y : Cabinet F) (X : Set (Fin n)) (δ : Fin n → ℕ) : Prop where
  bound : ∀ i ∈ X, δ i ≤ depthOf z i
  live : ∀ i ∈ X, depthOf y i = depthOf z i - δ i
  labels : ∀ i ∈ X, ∀ d, Level.label y i.val d = Level.label z i.val (δ i+d)
  length : ∀ i ∈ X, ∀ d, lengthAt (y.2 i.val) d = lengthAt (z.2 i.val) (δ i+d)
  rows : ∀ i ∈ X, (piles n y i).2.2 = (piles n z i).2.2
  falls : ∀ k < κ.1, ∀ i ∈ Old.area n κ k, i ∈ X → δ i ≤ aboveSlot κ i k →
    ∀ j ∈ Old.area n κ k, δ i = δ j ∧ j ∈ X
  rises : ∀ k < η.1, ∀ i ∈ Old.area n η k, i ∈ X →
    ∀ j ∈ Old.area n η k, δ i = δ j ∧ j ∈ X

namespace RegionMap
variable (v : RegionMap n κ η z y X δ) (a : Charted n κ χ z) (s : Charted n η χ' y)
include v a s

theorem overlap (u : k < κ.1) (x : i ∈ Old.area n κ k) (b : o < η.1)
    (w : i ∈ Old.area n η o) (g : i ∈ X)
    (d : aboveSlot κ i k = δ i + aboveSlot η i o) : Mount n κ η k o := by
  have e (j : Fin n) (y₁ : j ∈ Old.area n η o) :
      Level.label z j.val (aboveSlot κ i k) = (Old.pin n η o).val := by
    have h := s.level_at b y₁
    obtain ⟨p,q⟩ := v.rises o b i w g j y₁
    rw [v.labels _ q,← s.same_count b w y₁,← p,← d] at h
    exact h
  have t := Fin.ext ((a.level_at u x).symm.trans (e i w))
  have p := v.falls k u i x g (by omega)
  have l (j : Fin n) (y₁ : j ∈ Old.area n κ k) :
      j ∈ Old.area n η o := by
    obtain ⟨c,h⟩ := p j y₁
    have m := a.above_lt u y₁
    rw [← a.same_count u x y₁] at m
    apply s.coincide b w
    · rw [v.live _ h];omega
    rw [v.labels _ h,← c,← d,a.same_count u x y₁,a.level_at u y₁,t]
  have zq : Old.area n κ k = Old.area n η o := by
    apply Set.Subset.antisymm (fun j => l j)
    intro j y₁
    obtain ⟨c,h⟩ := v.rises o b i w g j y₁
    have m := s.above_lt b y₁
    rw [← s.same_count b w y₁,v.live _ h] at m
    exact a.coincide u x (by omega) ((congrArg Fin.val t.symm) ▸ e j y₁)
  have r (j : Fin n) (y₁ : j ∈ Old.area n κ k) :
      mountSlot κ j k = mountSlot η j o := by
    obtain ⟨c,h⟩ := p j y₁
    have m := a.above_eq u y₁
    have q := s.above_eq b (l j y₁)
    rw [← a.same_count u x y₁] at m
    rw [← s.same_count b w (l j y₁),v.live _ h] at q
    have := v.bound _ h
    omega
  refine ⟨u,b,zq,t,?_,?_,r⟩
  · rw [← s.duration_at b w,v.length _ g,← d,a.duration_at u x]
  funext j
  by_cases y₁ : j ∈ Old.area n κ k
  · rw [← a.delta_at u y₁,← s.delta_at b (l j y₁),r j y₁,v.rows _ (p _ y₁).2]
  rw [not_ne_iff.mp (mt (a.tape.inside _ u j) y₁)]
  rw [zq] at y₁
  exact (not_ne_iff.mp (mt (s.tape.inside _ b j) y₁)).symm

theorem recover (b : o < η.1) (w : i ∈ Old.area n η o) (g : i ∈ X) :
    ∃ k, Mount n κ η k o := by
  have t := s.above_lt b w
  rw [v.live _ g] at t
  obtain ⟨k,u,x,d⟩ := a.reverse_event (i:=i) (d:=δ i + aboveSlot η i o) (by omega)
  exact ⟨k,v.overlap a s u x b w g d.symm⟩

end RegionMap
end Pieces
end NR53.Repair.Actual.Middle.Veil
