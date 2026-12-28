import GMP.Mid.Clip
import GMP.Mid.Rates

/-! # Calendar bounds under the active cap -/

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

open GMP.Time
variable {len : ℕ} (hn : 0 < n) (lo : scale n (1/8) < (len:ℝ))
  (hi : (len:ℝ) ≤ scale n cutoff)

open Levels

structure Window (n m len s : ℕ) (kind : Kind) : Prop where
  lo : scale n (1/8) < (len:ℝ)
  hi : (len:ℝ) ≤ scale n cutoff
  priced : ∀ (_shape : Bounds.Input n m len (s+1)) (j : ℕ),
    ((Bounds.total n m len (s+1) kind * budget n j : ℕ) : ℝ) ≤
      (64*8^21)*3^j * Outer.rate n m j len
  moves : ∀ j, (budget n j:ℝ)*len ≤ 3^j * Budget.motion n len j

theorem twos (sh : Budget.Shape n m k) (range : Shelf.Mode.Range .pair n (2*k+1)) :
    Window n m (2*k+1) (Capped.cap n k) .pair := by
  obtain ⟨lo,hi⟩ := range
  have eq : Capped.cap n k = Time.cap n (2*k+1) (1/2) :=
    (Capped.j2 sh.vertices (Nat.succ_pos _) lo hi).2
  have pos := (Capped.cap_pos (k := k) sh.short).trans_eq eq
  rw [eq]
  refine ⟨lo,hi.trans (scale_mono sh.vertices (by norm_num [cutoff])),?_,?_⟩
  · intro shape j
    rw [Outer.rate_j2 lo hi]
    exact Bounds.pair_cost shape pos j
  exact fun j => movement sh.vertices j (Budget.motion_j2 lo hi) pos (by norm_num)

theorem threes (sh : Budget.Shape n m k) (range : Shelf.Mode.Range .third n (2*k+1)) :
    Window n m (2*k+1) (Capped.cap n k) .upper := by
  obtain ⟨lo,hi⟩ := range
  have eq : Capped.cap n k = Capped.j3Cap n (2*k+1) :=
    (Capped.j3 sh.vertices (Nat.succ_pos _) lo hi).2
  have le := eq.trans_le (Capped.j3_le_quota _ _)
  have pos := Capped.cap_pos (k := k) sh.short
  refine ⟨(scale_mono sh.vertices (by norm_num)).trans_lt lo,hi,?_,?_⟩
  · intro shape j
    rw [Outer.rate_j3 sh.vertices lo hi]
    exact Bounds.clipped_upper shape pos le j
  exact fun j => movement sh.vertices j (Budget.motion_j3 sh.vertices lo hi) (pos.trans_le le)
    (by norm_num)

end Middle
end GMP.Records
