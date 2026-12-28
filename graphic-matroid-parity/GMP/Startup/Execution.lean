import GMP.Startup.Parcels

/-!
# Evaluating the actual initializer
-/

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

def first (n m k : ℕ) (q : Delta.Room W) (T : Tables) (v : Tour.History.Data) :=
  Tracks.status n m (2*k+1) 0 (q,T) #[] v

def costBase (b c : ℕ) := meter b + Delta.initRate c + 6

theorem declare_spec (law : Indexed b W) (read : Shelf.WordLaw prep ask c)
    (sh : Budget.Shape n m k) (named : Routes.Named a.paths t)
    (stored : Plugs.Materialized (k,L,h.pack.1.1) U) :
    let x := office h L w v U
    let out := (declare prep).run x
    (∃ q, Delta.State h.emptyBag false ask c q ∧
      out.1 = (x.1,(Tracks.span n,(marks x).1),
        first n m k q (FrozenChart.Bag.cells h U a.rows) v)) ∧
    out.2 ≤ costBase b c * (m*Time.width n) := by
  let x := office h L w v U
  obtain ⟨table,fee⟩ := parcels_spec (w := w) (v := v) law sh stored
  obtain ⟨eq,ok,paid⟩ := Delta.initial_spec read sh h named L w v U (Shelf.policy n k) false
  refine ⟨⟨_,ok,?_⟩,?_⟩
  · change ((register prep x).1 = _)
    simp only [register,Reduction.ArrayCode.keep,Cost.bind,Cost.frame,x,table,assemble,Cost.mul,
      Cost.extend,Cost.alloc,ret,restored]
    rw [show ((Delta.initial prep).run (office h L w v U)).1.1 = office h L w v U from eq]
    rfl
  change (parcels x).2 + (((Delta.initial prep).run x).2 + 4 + 1) + 1 ≤ _
  have big := Nat.mul_pos sh.pairs (Time.width_pos sh.vertices)
  change ((Delta.initial prep).run x).2 ≤ _ at paid
  change (parcels x).2 ≤ _ at fee
  rw [costBase,Nat.add_mul,Nat.add_mul]
  omega

end GMP.Records
