import FastLDMI.Blocking.Pipe.Series.Decode

/-! The public result of a period contains the winner, live mask, palette, diagonal store and retained cursors. -/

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

variable {p : SearchResult d D K} {out : z₀.Log live} {bill : Spool.Bill (Index d)}

structure Reply (d : Curve.Sizes) (D K : Type) where
  cache : Local d K
  pages : Pages d
  live : SetOf d
  color : Index d → Index d
  choice : Victory d D K

def issue (z : BandInput d V W D K) (x : Curve.Schedule) (h : Curve.Balanced d)
    (p : SearchResult d D K) : Result (Reply d D K) :=
  let y := z.enter x h
  let m := z.deliveries x p
  let r := z.extract y.value p
  ⟨⟨y.value.cache,y.value.pages,y.value.live,p.value.2.colors,r.value⟩,
    callWith 3+y.cost+callWith 12+p.cost+callWith 3+m.cost+callWith 3+r.cost+
      fields 5+produce 5⟩

def Period (z : BandInput d V W D K) (x : Curve.Schedule) (h : Curve.Balanced d)
    (reply : Result (Reply d D K)) :=
  ∃ p, z.Routed (z.enter x h).value h p ∧ reply = z.issue x h p

theorem Period.unique {r t : Result (Reply d D K)}
    (p : z₀.Period x bal r) (q : z₀.Period x bal t) : r=t := by
  obtain ⟨_,a,rfl⟩ := p
  obtain ⟨_,b,rfl⟩ := q
  rw [a.unique b]

def fees (d : Curve.Sizes) (x : Curve.Schedule) (C n : ℕ) :=
  40000000000000*Fuel.tariff d x C*(n+d.trail)

def volume (z : BandInput d V W D K) (live : SetOf d) (out : z.Log live) :=
  z.roots live out + out.size + z.ids.length

theorem Trace.auxiliary (a : Numeric.Rates x C d) (e : 0 < x.base)
    (g : z₀.Admitted x a.shape live) (t : z₀.Trace live p out bill) :
    p.cost+(z₀.extract (z₀.enter x a.shape).value p).cost+100 ≤
      37000000000000*Fuel.scaled d (z₀.roots live out) out.size := by
  have z := t.controller a g.toRoom
  have w := t.decode_time a e g
  have f := Fuel.scale (roots:=z₀.roots live out) (requests:=out.size) a.shape
  have y := (Fuel.labor_facts (roots:=z₀.roots live out)
    (requests:=out.size) a.shape).2.2.2.2
  omega

end BandInput

end
end FastLDMI.Blocking.Tree
