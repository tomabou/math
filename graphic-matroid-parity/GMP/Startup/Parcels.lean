import GMP.Startup.Labels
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

variable {b : ℕ} {ℓ : Tracks.Ledger G}

def meter (b : ℕ) := 90 + 46*(b+23)

theorem boot_spec (sh : Budget.Shape n m k) :
    let q := boot (office h L w v U)
    q.1 = Bounds.header n m (2*k+1) (Tracks.dates n (2*k+1)) ∧
      q.2 ≤ 49+18*Time.width n := by
  obtain ⟨eq,fee⟩ := Bounds.start_spec n m (2*k+1) 0 0
  have le := (sizes sh).height
  change _ ≤ 49+9*Time.width n + 9*Levels.height (Tracks.dates n (2*k+1)) at fee
  refine ⟨eq,fee.trans (by omega)⟩

theorem parcels_spec (law : Indexed b W) (sh : Budget.Shape n m k)
    (stored : Plugs.Materialized (k,L,h.pack.1.1) U) :
    let x := office h L w v U
    let y := parcels x
    y.1 = (Bounds.header n m (2*k+1) (Tracks.dates n (2*k+1)),(marks x).1,h.pack.1.1,U) ∧
      y.2 ≤ meter b * (m*Time.width n) := by
  let x := office h L w v U
  have names : (marks x).1 = (marks x).1 ∧
      (marks x).2 ≤ 5 + numRows n m * (b+7) := by
    rw [← h.row_count]
    exact ⟨rfl,(law x).2.2⟩
  have clips := copy_spec (w := w) (v := v) stored
  have hdr := boot_spec (h := h) (L := L) (U := U) (w := w) (v := v) sh
  have data := Kernel.two_spec (g := copies) (e := x) names clips
  have result := Kernel.two_spec (f := boot) (g := lists) (e := x) hdr data
  have m₀ := sh.pairs
  have W₀ := Time.width_pos sh.vertices
  have m₁ := (Nat.le_mul_of_pos_right m W₀)
  have v₁ := (Nat.le_mul_of_pos_left (Time.width n) m₀)
  have r := sh.bound.trans (Nat.mul_le_mul_left 46 m₁)
  refine ⟨result.1,result.2.trans ?_⟩
  have rb := Nat.mul_le_mul_right b r
  unfold meter
  rw [Nat.add_mul, Nat.mul_right_comm 46 (b+23),Nat.mul_add (numRows n m),
    Nat.mul_add (46*(m*Time.width n))]
  omega

end GMP.Records
