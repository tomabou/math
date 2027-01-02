import NR15.Tier.UnMount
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

structure Mount (n : ℕ) [NeZero n] (κ κ' : Replace.Packet F) (k o : ℕ) : Prop where
  old : k < κ.1
  new : o < κ'.1
  zone : Old.area n κ k = Old.area n κ' o
  tip : Old.pin n κ k = Old.pin n κ' o
  time : (κ.2.1.2 k).2.2.2.1.toNat = (κ'.2.1.2 o).2.2.2.1.toNat
  same : Old.delta n κ k = Old.delta n κ' o
  rank : ∀ i ∈ Old.area n κ k, mountSlot κ i k = mountSlot κ' i o

theorem Mount.step (u : Mount n κ κ' k o) : Reel.step n κ k = Reel.step n κ' o := by
  rw [Reel.step,Reel.step,u.tip,u.same]

theorem Mount.unique (h : Charted n κ' χ y) (u : Mount n κ κ' k o)
    (v : Mount n κ κ' k l) : o = l := by
  have b := h.tape.pivot _ u.new
  have c := (show Old.pin n κ' o ∈ Old.area n κ k by rw [u.zone]; exact b)
  have d := (u.rank _ c).symm.trans (v.rank _ c)
  have w := c
  rw [v.zone] at w
  rcases lt_trichotomy o l with r|r|r
  · exact ((Charted.strict r b).ne d).elim
  · exact r
  exact ((Charted.strict r w).ne d.symm).elim

namespace Fallen
variable (a : Charted n κ χ z) (v : Fallen n z T y δ) (s : Clipped n y μ X)
include a v s

theorem overlap (u : k < κ.1) (x : i ∈ Old.area n κ k) (b : o < (bundle y μ).1)
    (w : i ∈ Old.area n (bundle y μ) o)
    (d : aboveSlot κ i k = δ i + aboveSlot (bundle y μ) i o) : Mount n κ (bundle y μ) k o := by
  have g := s.active b w
  have e (j : Fin n) (y₁ : j ∈ Old.area n (bundle y μ) o) :
      Level.label z j.val (aboveSlot κ i k) = (Old.pin n (bundle y μ) o).val := by
    have h := s.tape.level_at b y₁
    rw [s.label (s.active b y₁),v.names,← s.tape.same_count b w y₁,
      ← v.synchronized (s.same o b i w j y₁),← d] at h
    exact h
  have t := Fin.ext ((a.level_at u x).symm.trans (e i w))
  have p (j : Fin n) (y₁ : j ∈ Old.area n κ k) :
      δ i = δ j ∧ j ∈ X := by
    have r := v.retained a u x y₁ (by omega)
    exact ⟨r.1,s.fixed i j r.2 g⟩
  have l (j : Fin n) (y₁ : j ∈ Old.area n κ k) :
      j ∈ Old.area n (bundle y μ) o := by
    obtain ⟨c,h⟩ := p j y₁
    have m := a.above_lt u y₁
    rw [← a.same_count u x y₁] at m
    apply s.tape.coincide b w
    · rw [s.live h,v.height];omega
    rw [s.label h,v.names,← c,← d,a.same_count u x y₁,a.level_at u y₁,t]
  have zq : Old.area n κ k = Old.area n (bundle y μ) o := by
    apply Set.Subset.antisymm (fun j => l j)
    intro j y₁
    have c := v.synchronized (s.same o b i w j y₁)
    have h := s.tape.above_lt b y₁
    rw [← s.tape.same_count b w y₁,s.live (s.active b y₁),v.height] at h
    exact a.coincide u x (by omega) ((congrArg Fin.val t.symm) ▸ e j y₁)
  have r (j : Fin n) (y₁ : j ∈ Old.area n κ k) :
      mountSlot κ j k = mountSlot (bundle y μ) j o := by
    obtain ⟨c,h⟩ := p j y₁
    have m := a.above_eq u y₁
    have q := s.tape.above_eq b (l j y₁)
    have hb := s.live h
    rw [v.height] at hb
    rw [← a.same_count u x y₁] at m
    rw [← s.tape.same_count b w (l j y₁)] at q
    have := v.bound j
    omega
  refine ⟨u,b,zq,t,?_,?_,r⟩
  · rw [← s.tape.duration_at b w,s.full _ g,v.duration,← d,a.duration_at u x]
  funext j
  by_cases y₁ : j ∈ Old.area n κ k
  · rw [← a.delta_at u y₁,← s.tape.delta_at b (l j y₁),r j y₁]
    have m : piles n (dark y μ) j = piles n y j := s.full j (p j y₁).2
    rw [m,v.back]
  rw [not_ne_iff.mp (mt (a.tape.inside _ u j) y₁)]
  rw [zq] at y₁
  exact (not_ne_iff.mp (mt (s.tape.tape.inside _ b j) y₁)).symm

end Fallen
end NR53.Repair.Actual.Middle.Veil
