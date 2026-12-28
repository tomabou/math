import GMP.Invoices.Unit
import GMP.Mid.Card

/-! # Uniform constants for the two middle regimes -/

namespace GMP.Records

open GMP.Cost GMP.Search GMP.Search.Ordered.Input GMP.Panels UMP.HI
open GMP.Reduction.ArrayCode GMP.Outer GMP.Queries
open GMP.Near.Fixed

variable {n m k c d : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {L : Trail.Library} {U : Plugs.Store}
  {W : Type} {prep : Shelf.ReadWords W} {ask : Shelf.Get W} {w : W}
  {v : Tour.History.Data} {cmd : Kernel.Params}

attribute [local irreducible] FrozenChart.pack
open GMP.Shell.Meta

variable {b cap r q : ℕ} {ℓ : Tracks.Ledger G}
open GMP.Structures
open GMP.Panels.FrozenChart (batchWidth)
open Estimate (access budget multiplier)
variable {Y : Type} {sys : Posts.System Tracks.Badge Y} {tax : Fees} {a₀ d₀ j : ℕ}
namespace Middle

def Degree (sys : Posts.System Tracks.Badge Y) (tax : Fees) (j : ℕ) :=
  ∀ w : ℕ, Bounds.unit sys tax.rate w + Tracks.cost w + w^2 + w + 108 ≤ (w+2)^j

theorem degree (sys : Posts.System Tracks.Badge Y) (tax : Fees) : ∃ j, Degree sys tax j :=
  ((((Bounds.unit_poly sys tax.poly).add Tracks.cost_poly).add
    (.pow .arg 2)).add .arg).add (.const _)

variable (degree : Degree sys tax j)

include degree in
theorem entry (sh : Budget.Shape n m k) (d₀ a₀ : ℕ) :
    3*access tax.entries n m d₀ + a₀ + 14 ≤
      multiplier tax.entries d₀ a₀ * budget n j := by
  have hi := degree (Time.width n)
  have le : batchWidth n m ≤ 11 * budget n j := by
    have := sh.depth
    have := Time.width_pos sh.vertices
    unfold budget batchWidth
    omega
  have a := Nat.mul_le_mul_left d₀ le
  have b := tax.entries.long_history sh.vertices
  have e : Time.width n^2 ≤ budget n j := by unfold budget; omega
  have r : tax.entries.quote (Fees.visit (Time.width n)) ≤
      (tax.entries.quote 0+120000) * budget n j :=
    b.trans (Nat.mul_le_mul_left _ e)
  have v : 0 < budget n j := by unfold budget; positivity
  have := Nat.le_mul_of_pos_right a₀ v
  rw [access,multiplier,Nat.add_mul,Nat.add_mul,Nat.mul_assoc,Nat.add_mul,
    Nat.mul_comm 11 d₀,Nat.mul_assoc]
  omega

include degree in
theorem move (n k c : ℕ) :
    expense n k (transport n k c) ≤ (Delta.fee c+1)*budget n j*(2*k+1) := by
  have hi : 108 + Tracks.cost (Time.width n) ≤ budget n j := by
    have := degree (Time.width n); unfold budget; omega
  have le : Time.width n ≤ budget n j := by
    have := degree (Time.width n); unfold budget; omega
  have first : transport n k c ≤ Delta.fee c * budget n j * (2*k+1) := by
    rw [transport,Nat.mul_right_comm]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ le)
  have second := Nat.mul_le_mul_left (2*k+1) hi
  rw [Nat.mul_add] at second
  rw [expense,Nat.add_mul (Delta.fee c) 1,one_mul,Nat.add_mul _ (budget n j),
    Nat.mul_comm (budget n j)]
  omega


end Middle
end GMP.Records
