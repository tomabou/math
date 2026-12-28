import GMP.Mid.Window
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

open Levels
variable {kind : Kind} {p e g f u : ℕ} {K : ℝ}


structure Large (tax : Fees) (b c d₀ a₀ j : ℕ) (K : ℝ) : Prop where
  open_le : (b:ℝ) + (64*8^21)*3^j ≤ K
  move_le : ((Delta.fee c:ℝ)+1)*3^j ≤ K
  entry_le : (multiplier tax.entries d₀ a₀:ℝ)*3^j ≤ K
  charge_le : 8*3^j ≤ K

theorem large (tax : Fees) (b c d₀ a₀ j : ℕ) : ∃ K, 0 ≤ K ∧ Large tax b c d₀ a₀ j K := by
  let u := (b:ℝ) + (64*8^21)*3^j
  let v := ((Delta.fee c:ℝ)+1)*3^j
  let x := (multiplier tax.entries d₀ a₀:ℝ)*3^j
  let z := (8:ℝ)*3^j
  refine ⟨max (max u v) (max x z),?_,?_,?_,?_,?_⟩
  · exact (show 0 ≤ z by unfold z; positivity).trans ((le_max_right _ _).trans (le_max_right _ _))
  all_goals
    simp only [u,v,x,z,le_max_iff,le_refl]
    tauto

theorem initial (_sh : Budget.Shape n m k)
    (window : Window n m (2*k+1) cap kind)
    (sizes : Bounds.Input n m (2*k+1) (cap+1))
    (base : p+u ≤ b * (m*Time.width n))
    (opens : e ≤ Bounds.total n m (2*k+1) (cap+1) kind * budget n j) :
    ((p+e+u:ℕ):ℝ) ≤ ((b:ℝ) + (64*8^21)*3^j) * Outer.rate n m j (2*k+1) := by
  rw [Nat.add_right_comm,Nat.cast_add,add_mul]
  refine add_le_add ?_ ((Nat.cast_le.mpr opens).trans (window.priced sizes j))
  apply (Nat.cast_le.mpr base).trans
  rw [Nat.cast_mul,Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (Budget.width_rate _ _ _ _) (Nat.cast_nonneg _)

theorem move_real (_sh : Budget.Shape n m k)
    (degree : Degree sys tax j) (window : Window n m (2*k+1) cap kind) (c : ℕ) :
    (expense n k (transport n k c) : ℝ) ≤
      ((Delta.fee c:ℝ)+1)*3^j * Budget.motion n (2*k+1) j := by
  apply (Nat.cast_le.mpr (move degree n k c)).trans
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (window.moves j) (by positivity)

end Middle
end GMP.Records
