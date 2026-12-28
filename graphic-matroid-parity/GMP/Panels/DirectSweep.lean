import GMP.Panels.BackendCode

/-!
# Geometry-dependent data of a panel sweep

The phase index X describes the mathematical history of the
numerical rectangles. The remaining set of Euler ranks is an
additional index for the amortization argument, with no runtime
representation beyond the actual jump links.
-/

namespace GMP.Panels.Commit

open GMP.Cost Colors Dispatch Stack

variable {S X R : Type} {n : ℕ} {D : Service S}

structure Controller (D : Service S) (X R : Type) (n : ℕ) where
  entry : Staged S
  entryPrice : ℕ
  movePrice : ℕ
  height : ℕ
  levels : Fin n → ℕ
  tariff : ℕ
  labels : Labels
  central : Fin n → Fin n → Prop
  owner : Owners n
  order : Order n
  names : Names n R
  forest : Cuts.Forest
  scheme : Cuts.Scheme forest
  ranks : Cuts.Map n
  dates : X → Cuts.Dates
  catalog : X → Catalog D.directory n
  virtual : X → Board (Fin n)
  physical : X → Board R
  seed : X → Front (Fin n)
  good : X → Prop
  stored : X → Log → Book → Prop
  change : X → Traces n → X → Prop
  fuel : X → ℕ
  later : ∀ x p y, change x p y → fuel x ≤ fuel y + 1

namespace Controller

abbrev State (X : Type) := X × Finset ℕ

variable (G : Controller D X R n)

def fee := G.movePrice + 420*(G.height+1) + 2*G.entryPrice*G.height*G.height

def indexed (x : State X) (aux : Aux) : Prop :=
  G.stored x.1 aux.1.1 aux.2 ∧ Timing.Present G.scheme G.ranks (G.dates x.1) x.2 aux.1.2

def credit (x : State X) (aux : Aux) :=
  bills G.owner aux.1.1 G.scheme (G.dates x.1) x.2 + savings G.entryPrice aux.2 G.order

def arena : Arena (backend G.entry D) (State X) n where
  board x := G.virtual x.1
  catalog x := Frame.catalog (G.catalog x.1) (G.seed x.1) (G.indexed x) (G.credit x)
  good x := G.good x.1
  central := G.central
  height := G.height
  labels := G.labels
  change x p y := G.change x.1 p y.1
  fuel x := G.fuel x.1
  later x p y := G.later x.1 p y.1
  tariff := G.tariff
  fee := G.fee

variable {G} {x : X} {U : Finset ℕ} {u : Front (Fin n)}
  {j : Log} {t : Timing} {b : Book} {a : Buffer} {s : Desk S}

structure Ready (G : Controller D X R n) (x : X) (U : Finset ℕ)
    (u : Front (Fin n)) (a : Buffer) (j : Log) (t : Timing) (b : Book) (s : Desk S) :
    Prop where
  good : G.good x
  layout : G.stored x j b
  timing : Timing.Present G.scheme G.ranks (G.dates x) U t
  tied : (G.seed x).Refines u
  fit : Fits (G.catalog x) u s
  accurate : (G.virtual x).Accurate u
  space : G.height < a.size

theorem present :
    G.arena.Present (x,U) u (work a j t b s) ↔ Ready G x U u a j t b s := by
  constructor
  · intro h
    obtain ⟨⟨⟨layout,timing⟩,tied⟩,fit⟩ := Frame.fits.mp h.fit
    exact ⟨h.good,layout,timing,tied,fit,h.accurate,h.space⟩
  · intro h
    refine ⟨h.good,?_,h.accurate,h.space⟩
    exact Frame.fits.mpr ⟨⟨⟨h.layout,h.timing⟩,h.tied⟩,h.fit⟩

theorem account (G : Controller D X R n) (x : X) (U : Finset ℕ)
    (u : Front (Fin n)) (a : Buffer) (j : Log) (t : Timing) (b : Book) (s : Desk S) :
    G.arena.account (x,U) u (work a j t b s) =
    bills G.owner j G.scheme (G.dates x) U + savings G.entryPrice b G.order +
      fund (G.catalog x) u s :=
  Frame.fund_eq (G.catalog x) (G.seed x) (G.indexed (x,U)) (G.credit (x,U))
    u ((j,t),b) s.1 s.2

end Controller
end GMP.Panels.Commit
