import FastLDMI.Audit.MutableLease.Resolve
import FastLDMI.Audit.Epoch.Live

/-! # Tables selected by the actual online pass determine the edit traces -/

open LDMI
namespace FastLDMI.Audit.MutableLease
open Blocking.Route Blocking.Route.Pipe Blocking.Route.Pipe.Memo
  Blocking.Route.Pipe.Memo.Conveyor Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Control Steps EpochAudit
noncomputable section

set_option maxHeartbeats 190000
set_option maxRecDepth 2600
set_option synthInstance.maxSize 2300

open Blocking.Route.Pipe.Memo.Conveyor.Scalar.Numeric (Table Service)
variable {X V B K D : Type} [LinearOrder X] [Field K] [DecidableEq K] [Fintype X]
    {N cap batch lim : ℕ} {U : Service N V B K} {w : Zone (Fin N) X K}
    {μ : List X} {hs : List (Finset (Fin N))} {bs : List (Bid D (Fin N) K)}
    {data : LocalData (Fin N) K} {clear : Finset (Fin N)}
    {r r' : MM.Result (List (Table N K))}
local notation "Return" => Decision (Fin N) D × Resolution D (Fin N) K
local notation "Bids" => List (Bid D (Fin N) K)


def post (w : Zone (Fin N) X K) (μ : List X) (hs : List (Finset (Fin N))) (bs : Bids)
    (q : MM.Result (Decision (Fin N) D)) (s : MM.Result (Sheet (conveyor w μ hs D).stack))
    (t : Account (Fin N) X K (Resolution D (Fin N) K)) : Account (Fin N) X K (Return) :=
  let u := postage w μ hs bs q s t.fixed
  ⟨u.value,u.cost,t.layers⟩

theorem post_total (clear : Finset (Fin N)) (w : Zone (Fin N) X K) (μ : List X)
    (hs : List (Finset (Fin N))) (bs : Bids)
    (q : MM.Result (Decision (Fin N) D)) (s : MM.Result (Sheet (conveyor w μ hs D).stack))
    (t : Account (Fin N) X K (Resolution D (Fin N) K)) :
    (post w μ hs bs q s t).total clear = postage w μ hs bs q s (t.total clear) := by
  simp only [Account.total,Account.charge,post,postage,Account.fixed]
  congr 1
  omega

def Stream (data : LocalData (Fin N) K) (U : Service N V B K)
    (w : Zone (Fin N) X K) (μ : List X) (hs : List (Finset (Fin N)))
    (cap batch lim : ℕ) (bs : Bids) (p : Account (Fin N) X K (Return))
    (r : MM.Result (List (Table N K))) :=
  let z := online data U w μ hs cap batch lim bs
  let a := conveyor w μ hs D
  let xs := (copyBefore z.1.value.position bs).value
  r = z.2 ∧ ∃ m ms, z.2.value = m::ms ∧
    ∃ s, ReplayOn data m (stackCode w μ hs D) a.init xs z.1.value.answer s ∧
      ∃ t, ResolutionRun data m w hs bs (stripRun w μ hs s.value).value t ∧
        p = post w μ hs bs z.1 s t

variable {p q : Account (Fin N) X K (Decision (Fin N) D × Resolution D (Fin N) K)}
    {y : EpochAudit.Output N D K}

theorem Stream.unique (h : Stream data U w μ hs cap batch lim bs p r)
    (v : Stream data U w μ hs cap batch lim bs q r') : p = q ∧ r = r' := by
  obtain ⟨rfl,_,_,a,s,b,t,i,rfl⟩ := h
  obtain ⟨rfl,_,_,e,s',b',t',i',rfl⟩ := v
  obtain ⟨rfl,rfl⟩ := List.cons.inj (a.symm.trans e)
  cases b.unique b'
  cases i.unique i'
  exact ⟨rfl,rfl⟩

theorem Stream.sound (e : clear = ∅) (h : Stream data U w μ hs cap batch lim bs p r) :
    Live data U w μ hs cap batch lim bs (p.total clear) r ∧
      p.Valid clear ∧ p.layers.length = hs.length := by
  obtain ⟨rfl,m,ms,a,s,b,t,i,rfl⟩ := h
  have g := i.sound e
  exact ⟨⟨rfl,m,ms,a,s,b,_,g.1,post_total ..⟩,g.2⟩

theorem from_live (e : clear = ∅) (h : Live data U w μ hs cap batch lim bs y r) :
    ∃ p, Stream data U w μ hs cap batch lim bs p r ∧ y = p.total clear := by
  obtain ⟨rfl,m,ms,a,s,b,t,i,rfl⟩ := h
  obtain ⟨t',g,rfl⟩ := resolve e i
  exact ⟨_,⟨rfl,m,ms,a,s,b,t',g,rfl⟩,(post_total ..).symm⟩

end
end FastLDMI.Audit.MutableLease
