import GMP.Press.Fresh
import GMP.Press.Commit
import GMP.Press.Credit

/-! # Uniform coupon size for both middle regimes -/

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


open GMP.Panels.FrozenChart

def Funding (c r : ℕ) :=
  ∀ {W : Type} {n m k} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
    {t : State (Node n m) Bit} {a : Frozen.Archive} {h : FrozenChart G s t k a}
    {L L' : Trail.Library} {U : Plugs.Store} {ask : Shelf.Get W} {w' : W} {P : Tour.Points},
    Budget.Shape n m k → Trail.Valid h L → Plugs.Materialized (k,L,h.pack.1.1) U →
    Trail.Valid h L' → (∃ rot, Tour.Realizes G (Refresh.onTree s h.roots) rot (Tour.rankAt P)) →
    h.Extracts ask w' c → ∃ (E₀ : h.Printer) (fee : ℕ),
      E₀.Installed (h.stems L' a.rows P w',U) ask fee ∧ fee ≤ r*((2*k+1)*Time.width n)

theorem funding (c : ℕ) : ∃ r, Funding c r := by
  obtain ⟨d,prime⟩ := Printer.price c
  obtain ⟨a₀,first⟩ := Plugs.selectCode.bounded
  obtain ⟨b₀,second⟩ := sheetCode.bounded
  refine ⟨44*d+4*a₀+b₀+26,?_⟩
  intro W n m k G s t a h L L' U ask w' P sh lib stored valid base ok
  obtain ⟨rot,order⟩ := base
  have ready := prime valid h.chart order ok
  have written := Printer.produces lib stored ready first
  refine ⟨_,_,⟨⟨_,_,written,second,rfl⟩,rfl⟩,?_⟩
  have w := Time.width_pos sh.vertices
  have u : batchWidth n m ≤ 11*Time.width n := by
    have := sh.depth
    unfold batchWidth
    omega
  have h := Nat.mul_le_mul (Nat.mul_le_mul_left d u) (show k+1 ≤ 2*k+1 by omega)
  have pos := Nat.mul_pos (show 0 < 2*k+1 by omega) w
  have a₁ := Nat.le_mul_of_pos_right (4*a₀+b₀+26) pos
  ring_nf at h a₁ ⊢
  omega

theorem allowance {r cap fee : ℕ} (sh : Budget.Shape n m k)
    (total : cap*(2*k+1)^2 ≤ n) (price : fee ≤ r*((2*k+1)*Time.width n)) :
    advance cap k fee ≤ (4*r) * (m*Time.width n) := by
  calc
    _ ≤ cap*((2*k+1)*(r*((2*k+1)*Time.width n))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) price)
    _ = r*(cap*(2*k+1)^2*Time.width n) := by ring
    _ ≤ r*(4*m*Time.width n) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (total.trans sh.dense))
    _ = _ := by ring

end GMP.Press
