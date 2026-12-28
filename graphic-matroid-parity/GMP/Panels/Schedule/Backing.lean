import GMP.Panels.Schedule.Billing
import GMP.Panels.Schedule.Registration
import GMP.Panels.Schedule.Handling
import GMP.Queries.Posts.Service

/-!
# Starting a table from a registered initial date

The declaration supplies the same date used by the initial
catalog. Its reserve discharges the catalog's initial credit.
-/

namespace GMP.Panels.Shelf

open GMP.Cost GMP.Search GMP.Graphic GMP.Search.Ordered.Input GMP.Driver UMP.HI
open GMP.Reduction.ArrayCode GMP.Outer

variable {n m k c d : ℕ} {K C : ℝ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}

open GMP.Queries GMP.Shell.Meta

variable {W R Y : Type} {f : Posts.System R Y} {r : R} {e : Scalar Bit R}
  {π : Posts.Plan f (numRows n m)} {x : Posts.Date π}
  {declare : Declare W R Y} {prep : ReadWords W} {ask : Get W} {build : Translate}
  {L : Trail.Library} {P : IndexIn → FixedStore → Prop}
  {h : FrozenChart G s t k a} {ε : Bool} {cmd : Kernel.Params}
  {w : W} {v : Tour.History.Data} {U : FixedStore}
  {mode : Mode} {D : Dispatch.Service (Posts.State f)}
  {p : Stack.Trial (Commit.Aux × Prepared W × Posts.State f)}

/-- A row declaration is charged at its actual run time. -/
def Opened (declare : Declare W R Y) (r : R) (x : Posts.Date π)
    (h : FrozenChart G s t k a) (ε : Bool) (cmd : Kernel.Params) (L : Trail.Library)
    (w : W) (v : Tour.History.Data) (U : FixedStore) : Prop :=
  π.r = r ∧ x.base.Refines (h.atStart ε) ∧ π.p.date x.index = 0 ∧
    ∃ a₀ y, (declare.run (static h L w v U,resident h cmd ε v)).1 =
      (static h L w v U,(π.b,a₀),y) ∧ x.labels a₀ ∧ x.config y

def openedCost (declare : Declare W R Y) (x : Posts.Date π)
    (h : FrozenChart G s t k a) (ε : Bool) (cmd : Kernel.Params) (L : Trail.Library)
    (w : W) (v : Tour.History.Data) (U : FixedStore) :=
  (declare.run (static h L w v U,resident h cmd ε v)).2 + π.opening + x.reserve

def Backing (mode : Mode) (D : Dispatch.Service (Posts.State f))
    (declare : Declare W R Y) (r : R) (ask : Get W)
    (P : IndexIn → FixedStore → Prop)
    (p : Stack.Trial (Commit.Aux × Prepared W × Posts.State f))
    (c j : ℕ) (K : ℝ) : Prop :=
  ∀ {n m k : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
      {t : State (Node n m) Bit} {a : Frozen.Archive},
    Budget.Shape n m k → 0 < k → Lower G.matrix s (Driver.dist k) →
    mode.Range n (Driver.dist k) → ∀ h : FrozenChart G s t k a,
    Change.Lineage G.matrix s t h.code → Routes.Named a.paths t →
    ∀ L, GMP.Trail.Valid h L →
    ∀ w v U, Certified h ask c w v → P (k,L,h.pack.1.1) U →
    ∃ (π : Posts.Plan f (numRows n m)) (x : Posts.Date π)
        (N : h.Numeric mode.thick (Room.service (Prepared W) D)),
      Opened declare r x h mode.thick (policy n k) L w v U ∧ Equipped N p ∧
      (∀ y, Posts.Good x (h.atStart mode.thick) y →
        N.base.valid (h.atStart mode.thick) (static h L w v U,y) ∧
        N.base.credit (h.atStart mode.thick) (static h L w v U,y) ≤
          Posts.credit x (h.atStart mode.thick) y) ∧
      Invoice n m k j K (openedCost declare x h mode.thick (policy n k) L w v U)
        N.entryPrice N.movePrice N.tariff N.base.price
end GMP.Panels.Shelf

namespace GMP.Panels.Shelf

open GMP.Cost GMP.Search GMP.Graphic GMP.Search.Ordered.Input GMP.Driver UMP.HI
open GMP.Reduction.ArrayCode GMP.Outer

variable {n m k c d : ℕ} {K C : ℝ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}

open GMP.Queries GMP.Shell.Meta

variable {W R Y : Type} {f : Posts.System R Y} {r : R} {e : Scalar Bit R}
  {π : Posts.Plan f (numRows n m)} {x : Posts.Date π}
  {declare : Declare W R Y} {prep : ReadWords W} {ask : Get W} {build : Translate}
  {L : Trail.Library} {P : IndexIn → FixedStore → Prop}
  {h : FrozenChart G s t k a} {ε : Bool} {cmd : Kernel.Params}
  {w : W} {v : Tour.History.Data} {U : FixedStore}
  {mode : Mode} {D : Dispatch.Service (Posts.State f)}
  {p : Stack.Trial (Commit.Aux × Prepared W × Posts.State f)}

variable {j : ℕ}

attribute [local irreducible] Capped.params Capped.cap policy epsilon
attribute [local irreducible] FrozenChart.charts FrozenChart.pack static

theorem Backing.client (e : Scalar Bit R)
    (read : WordLaw prep ask c) (gen : Generates build P d) (nn : 0 ≤ K)
    (back : Backing mode D declare r ask P p c j K) : Conditional mode := by
  apply Charged.client (v := mode) (D := Room.service (Prepared W) D)
    (setup := startup prep build f r e declare) (p := p) (c := j)
    (K := initialRate c d + K) (by positivity)
  intro n m k G s t a sh pos hs range h line named L lib
  obtain ⟨w,v,U,cert,material,first,paid⟩ :=
    install_spec read gen sh named lib (policy n k) mode.thick
  obtain ⟨π,x,N,opened,equipped,boot,invoice⟩ :=
    back sh pos hs range h line named L lib w v U cert material
  obtain ⟨defeq,sub,fresh,a₀,y,declared,base,active⟩ := opened
  obtain ⟨same,good,fee⟩ :=
    startup_at (e:=e) sh first paid defeq declared sub fresh base active
  obtain ⟨valid,credit⟩ := boot _ good
  rw [← same] at valid credit
  refine ⟨N,equipped,valid,invoice.increase ?_⟩
  rw [openedCost,← add_assoc,← add_assoc]
  exact (Nat.add_le_add_left credit _).trans fee
end GMP.Panels.Shelf
