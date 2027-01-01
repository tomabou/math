import FastLDMI.Blocking.Pipe.Series.Tickets

/-! A bounded block of anticipated insertions. Requests are served only from columns issued by this block. -/

namespace FastLDMI.Blocking.Tree
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag
open MM (Result Bound tabulate)
open Control Numeric Numeric.Power
noncomputable section

variable {V W D K : Type} [Field K] [DecidableEq K]
    {N m n k b c t h j i r q z ℓ C G L M a : ℕ} {x : Curve.Schedule} {d : Curve.Sizes}
    {θ : MM.Kernels} {u v : Fin N} {S P T R U H : Finset (Fin N)} {φ ψ : Fin N → Fin N}

namespace BandInput
variable {z₀ : BandInput d V W D K} {live : SetOf d} {bal : Curve.Balanced d}

def raw (z : BandInput d V W D K) := matrix z.table z.lens
def asks (z : BandInput d V W D K) := z.claims.map (Ticket.bid z.raw)
def fresh (z : BandInput d V W D K) (x : Curve.Schedule) (h : Curve.Balanced d) :=
  Wall.fresh (Mosaic.standard h) x.seeds.columns x.base d.bulk z.table z.lens z.ids z.cache

def data (z : BandInput d V W D K) (x : Curve.Schedule) (h : Curve.Balanced d) :=
  Wall.expose (Mosaic.standard h) (z.fresh x h).value

def screen (z : BandInput d V W D K) (x : Curve.Schedule) (h : Curve.Balanced d) :=
  Mosaic.screen x h z.table z.lens (z.data x h).value

def activate (z : BandInput d V W D K) (x : Curve.Schedule) (h : Curve.Balanced d) :=
  Mosaic.checkLive x h z.table z.lens (z.data x h).value z.avail z.sources
    (writeSet z.ids).value z.pages

def color (z : BandInput d V W D K) (live : SetOf d) :=
  renew z.prior (live \ z.sources) z.palette

structure Prepared (d : Curve.Sizes) (D K : Type) where
  cache : Local d K
  data : LocalData (Fin d.capacity) K
  pages : Pages d
  live : SetOf d
  ordinary : SetOf d
  color : Index d → Index d
  labels : List (Request D d.capacity K)

def enter (z : BandInput d V W D K) (x : Curve.Schedule) (h : Curve.Balanced d) :
    Result (Prepared d D K) :=
  let f := z.fresh x h
  let v := Wall.expose (Mosaic.standard h) f.value
  let t := writeSet z.ids
  let r := Mosaic.checkLive x h z.table z.lens v.value z.avail z.sources t.value z.pages
  let m := subtract r.value.live z.sources
  let o := paletteUpdate z.prior m.value z.palette
  let b := Ticket.offer f.value.base z.claims
  ⟨⟨f.value,v.value,r.value.page,r.value.live,m.value,o.value,b.value⟩,
    fields 10+fields 9+fields 6+callWith 8+f.cost+callWith 2+v.cost+callWith 1+t.cost+
    callWith 8+r.cost+fields 2+callWith 2+m.cost+callWith 3+o.cost+fetch1+callWith 2+b.cost+
    produce 7⟩

def initial (z : BandInput d V W D K) (x : Curve.Schedule) (h : Curve.Balanced d)
    (live : SetOf d) : Prepared d D K :=
  ⟨(z.fresh x h).value,(z.data x h).value,(z.activate x h).value.page,live,live \ z.sources,
    z.color live,z.asks⟩

end BandInput

end
end FastLDMI.Blocking.Tree
