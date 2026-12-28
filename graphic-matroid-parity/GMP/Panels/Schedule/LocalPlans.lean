import GMP.Panels.Schedule.Backing
import GMP.Room.Install
import GMP.Plugs.Generate
import GMP.Plugs.Uniform

/-!
# One checked table procedure from a family of registry plans

The declaration, contact reader and comparison protocol are fixed
programs, independent of the input. Their prices and semantic
invariants may refer to the frozen table and its actual first date.
-/

namespace GMP.Panels.Shelf

open GMP.Cost GMP.Search GMP.Graphic GMP.Search.Ordered.Input GMP.Driver UMP.HI
open GMP.Reduction.ArrayCode GMP.Outer

variable {n m k c d : ℕ} {K C : ℝ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}

variable {h : FrozenChart G s t k a} {ε : Bool} {S : Type} {D : Dispatch.Service S}

def switch (D : Dispatch.Service S) (E : Commit.Staged S) :
    Option (Short.Tools S) → Stack.Trial (Commit.Aux × S)
  | .none => Commit.ordinaryTrial D E
  | some H => Commit.shortTrial D E H

theorem switch_ok (N : h.Numeric ε D) (τ : Option (Short.Tools S))
    (ok : ∀ B x, N.valid B x → B.Bounded ε →
      Offers D (B.view ε).virtual (N.catalog B x) k τ) :
    Equipped N (switch D N.entry τ) := by
  cases τ with
  | none => exact .inl ⟨rfl,ok⟩
  | some H => exact .inr ⟨H,rfl,ok⟩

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

variable {A : Room.Contact W (Posts.State f)} {τ : Option (Short.Tools (Posts.State f))}
  {d₀ a₀ j : ℕ} {N : h.RegistryPlan ε D}

def Matches (x : Posts.Date π) (N : h.RegistryPlan ε D) :=
  ∀ y, Posts.Good x (h.atStart ε) y →
    (N.catalog h.emptyBag N.start).valid (h.atStart ε) y ∧
    (N.catalog h.emptyBag N.start).credit (h.atStart ε) y ≤ Posts.credit x (h.atStart ε) y

def Declared (mode : Mode) (D : Dispatch.Service (Posts.State f))
    (declare : Declare W R Y) (r : R) (ask : Get W)
    (A : Room.Contact W (Posts.State f)) (τ : Option (Short.Tools (Posts.State f)))
    (c d₀ a₀ j : ℕ) (K : ℝ) : Prop :=
  ∀ {n m k : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
      {t : State (Node n m) Bit} {a : Frozen.Archive},
    Budget.Shape n m k → 0 < k → Lower G.matrix s (Driver.dist k) →
    mode.Range n (Driver.dist k) → ∀ h : FrozenChart G s t k a,
    Change.Lineage G.matrix s t h.code → Routes.Named a.paths t →
    ∀ L, GMP.Trail.Valid h L →
    ∀ w v U, Certified h ask c w v → Plugs.Materialized (k,L,h.pack.1.1) U →
    ∃ (π : Posts.Plan f (numRows n m)) (x : Posts.Date π)
        (N : h.RegistryPlan mode.thick D) (d : ℕ),
      Opened declare r x h mode.thick (policy n k) L w v U ∧ Matches x N ∧
      d₀ * FrozenChart.batchWidth n m ≤ d ∧
      N.ProbeLaw A (h.stems L a.rows v.1.1 w) U d ∧
      (∀ B i, N.valid B i → B.Bounded mode.thick →
        Offers D (B.view mode.thick).virtual (N.catalog B i) k τ) ∧
      Invoice n m k j K (openedCost declare x h mode.thick (policy n k) L w v U)
        (3*d+a₀+14) N.movePrice N.tariff (N.catalog h.emptyBag N.start).price

def translate : Translate := ⟨Plugs.generate,Plugs.generate_checked⟩

theorem Certified.extracts (q : Certified h ask c w v) : h.Extracts ask w c := by
  intro J j x sc
  obtain ⟨X,eqn,record,fee⟩ := q.active J j x sc
  exact ⟨congrArg Prod.fst eqn,(congrArg Prod.snd eqn).symm ▸ record,fee⟩

attribute [local irreducible] Capped.params Capped.cap policy epsilon
attribute [local irreducible] FrozenChart.charts FrozenChart.pack

theorem declaration (e : Scalar Bit R) (read : WordLaw prep ask c)
    (supply : ∀ d₀ a₀, ∃ j K, 0 ≤ K ∧ Declared mode D declare r ask A τ c d₀ a₀ j K) :
    Conditional mode := by
  obtain ⟨d₀,prepare⟩ := FrozenChart.preparation_price c
  obtain ⟨a₀,fixed⟩ := Commit.routeCode.bounded
  obtain ⟨j,K,nn,client⟩ := supply d₀ a₀
  obtain ⟨d₁,gen⟩ := Plugs.generation
  apply Backing.client (D := D) (declare := declare) (r := r)
    (P := Plugs.Materialized) (build := translate) (d := d₁)
    (p := switch (Room.service (Prepared W) D) (Room.reader ask A) (τ.map (tools (Prepared W))))
    (j := j) e read gen nn
  intro n m k G s t a sh pos hs range h line named L lib w v U cert stored
  obtain ⟨π,x,N,d,opened,base,le,probe,offers,invoice⟩ :=
    client sh pos hs range h line named L lib w v U cert stored
  obtain ⟨rot,ord⟩ := cert.first
  have ready := prepare lib h.chart ord cert.extracts
  let z := N.install ready le probe lib a₀ fixed
  refine ⟨π,x,z,opened,switch_ok z _ ?_,?_,invoice⟩
  · intro B i ok b
    exact offers_lift _ (offers B i ok b)
  · intro y good
    obtain ⟨valid,credit⟩ := base y good
    exact ⟨⟨⟨rfl,rfl⟩,valid⟩,credit⟩

end GMP.Panels.Shelf

