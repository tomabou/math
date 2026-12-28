import GMP.Press.Labels
import GMP.Startup.Parcels

/-! # The table and the comparison header -/

namespace GMP.Press

open GMP.Cost GMP.Search GMP.Search.Ordered.Input GMP.Panels UMP.HI
open GMP.Reduction.ArrayCode GMP.Outer GMP.Queries
open GMP.Near.Fixed

variable {n m k c d : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {L : Trail.Library} {U : Plugs.Store}
  {W : Type} {prep : Shelf.ReadWords W} {ask : Shelf.Get W} {w : W}
  {v : Tour.History.Data} {cmd : Kernel.Params}

attribute [local irreducible] FrozenChart.pack
variable {w' : W} {ε : Bool}

variable {L' : Trail.Library} {q : ℕ}

open GMP.Shell.Meta
variable {b cap fee : ℕ} {K : Kit W} {ℓ : Tracks.Ledger G}


def packet (x : Shelf.Office W) : Run Records.Parcels :=
  Kernel.two header (Kernel.two labels Records.copies) x

theorem packet_checked :
    Checked Bit (fun x : Shelf.Office W => keep x (packet x)) := by
  refine Kernel.two_checked header_checked
    (Kernel.two_checked (Shelf.develop_checked _ nameCode) (Kernel.two_checked ?_ ?_))
  · exact Kernel.duplicate_checked _ (by unfold Shelf.ledger; certify_cost) (by certify_cost)
  exact Kernel.duplicate_checked _ (by certify_cost) (by certify_cost)

theorem packet_spec (law : SheetCost b W) (sh : Budget.Shape n m k)
    (fit : Bounds.Input n m (2*k+1) (cap+1))
    (len : cmd.1 = 2*k+1) (days : cmd.2.1 = cap)
    (stored : Plugs.Materialized (k,L,h.pack.1.1) U) :
    let x := Delta.opening h L w v U cmd ε
    let y := packet x
    y.1 = (Bounds.header n m (2*k+1) (cap+1),(labels x).1,h.pack.1.1,U) ∧
      y.2 ≤ Records.meter b * (m*Time.width n) := by
  let x := Delta.opening h L w v U cmd ε
  have names : (labels x).1 = (labels x).1 ∧
      (labels x).2 ≤ 5 + numRows n m * (b+7) := by
    rw [← h.row_count]
    exact ⟨rfl,(law x).2.2⟩
  have clips := Records.copy_spec (w := w) (v := v) stored
  have hdr := header_spec (h := h) (L := L) (U := U) (w := w) (v := v) (ε := ε) fit len days
  have data := Kernel.two_spec (g := Records.copies) (e := x) names clips
  have result := Kernel.two_spec (f := header) (g := Kernel.two labels Records.copies)
    (e := x) hdr data
  have m₀ := sh.pairs
  have W₀ := Time.width_pos sh.vertices
  have m₁ := Nat.le_mul_of_pos_right m W₀
  have v₁ := Nat.le_mul_of_pos_left (Time.width n) m₀
  have r := sh.bound.trans (Nat.mul_le_mul_left 46 m₁)
  refine ⟨result.1,result.2.trans ?_⟩
  have rb := Nat.mul_le_mul_right b r
  unfold Records.meter
  rw [Nat.add_mul,Nat.mul_right_comm 46 (b+23),Nat.mul_add (numRows n m),
    Nat.mul_add (46*(m*Time.width n))]
  omega

end GMP.Press
