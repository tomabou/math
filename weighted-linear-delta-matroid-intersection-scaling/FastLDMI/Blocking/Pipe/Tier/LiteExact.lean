import FastLDMI.Blocking.Pipe.Tier.LiteRecorded

/-! The winning checkpoint has a unique compact replay. Its size is bounded by the same tested bill. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite
open Finset LDMI Micro Arms.Dag Spool
open MM (Result)
open Control
noncomputable section
variable {I X Y K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {T S L H U V : Finset I} {F Z : Finset X} {A B : I → I → K}
    {i j k : I} {a b e : X} {x y : I → K} {φ ψ : I → I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X} {c : Machine I X}
    {m n t u v : ℕ}

variable [Fintype I] [Fintype X] {w : Zone I X K}
    {q : Room d} {s : Domain I} {D P Q R J : Type}
    {p : Driver I P Q R} {st : R} {g : P → R} {r : R} {ep : Pulse I Q}

open Flow
variable {rq : Room w.plan.slot} {limit W depth L₀ W₀ : ℕ}
    {σ : ℕ → X} {z : Layout I q} {μ : List X} {hs : List (Finset I)}
    {bill : Spool.Bill I} {xs : List P} {ys : List Q} {win : Bool}
    {ln : Memo.Link X I K} {cap : ℕ} {bids : List (Bid D I K)}

namespace Station
variable {g₀ : Pilot w rq hs} {u₀ : TrackList w rq L hs}
   {lower : Assembly I (Mail X I K)}


variable {π : Ports X} {width quota : ℕ} {R₀ Z₀ : Finset I}
    {result : Journal X (Receiver X I K ln.Queue) I K}
    {ans₀ : Arrival X I K ln.Queue} {rs₀ : List (Arrival X I K ln.Queue)}
    {first last : ln.Queue} {out₀ out₁ : List (Reply I K)}
    {strip : Sheet lower.stack} {out : Ending D ln} {loads : List Census}
theorem starts (u : Cascade A S c μ π cap L hs ln) : S ⊆ L := by
  cases u with
  | bottom => exact Subset.rfl
  | push t => exact t.guide.subset

variable (g : Pilot w rq hs)

theorem recorded_full (u : Cascade w.matrix w.sources w.plan μ w.ports cap w.live hs ln)
    (s : Scan w.plan.row w.sources w.live w.stamp ln ln.first w.plan.base bids out)
    (e : Feed w.matrix w.sources w.live U w.plan μ quota width ln
      out.next R₀ out.winner.isSome)
    (h : 2 * U.card + width + hs.length ≤ quota) (z : quota ≤ cap) :
    ∃ a, Roll (engine μ g D) (taken out) out.winner.isSome a ∧
      Narrow w μ g.body a.2.2 ∧
      Obtained w hs bids (saved μ g D a) (reportEnding out) := by
  have pre : Prefix w.matrix w.sources w.live w.live := by
    refine ⟨Subset.rfl,?_,by simp [Blank]⟩
    exact starts u
  obtain ⟨s₀,o,l,i,y,r⟩ := recorded w g.body pre u e h z
  obtain ⟨rs,b,k⟩ := read_scan s
  obtain rfl := b.unique u.sound.unique r
  obtain ⟨_,v,ms,c,p⟩ := trigger s
  have a : out.next.log = ms := c
  subst ms
  obtain ⟨events,t,f⟩ := logExists p
  have j : events.filterMap present = (taken out).map (openBit w.plan.row w.live) :=
    f.flags (open_rule ..)
  have m := mount_roll f l
  obtain ⟨_,_,n⟩ := row_roll (all_marked v) m
  refine ⟨_,n,i,rs,y,?_⟩
  simpa only [saved,j] using k

theorem exact_result (p : Palette w.matrix w.sources w.live w.plan.base)
    (l : Sockets w.plan μ w.ports cap) (v : Stamps μ bids.length w.stamp)
    (r : 2 * Fintype.card I + 2 * bids.length + hs.length ≤ cap)
    (u : Cascade w.matrix w.sources w.plan μ w.ports cap w.live hs ln)
    (s : Scan w.plan.row w.sources w.live w.stamp ln ln.first w.plan.base bids out)
    (k : Test (lead w.flag w.matrix w.sources w.plan μ w.ports w.live hs w.stamp)
      (taken out) out.winner.isSome bill) :
    ∃ a, Scalar.Causal (engine μ g D).stack (engine μ g D).init (taken out)
        out.winner.isSome bill a ∧
      (saved μ g D a).volume ≤ bill.ticks ∧
      Obtained w hs bids (saved μ g D a) (reportEnding out) := by
  have y := s.feed p l v (by omega)
  have e := s.log.2.1
  have m : Feed w.matrix w.sources w.live (invoices w.T w.plan.base out.paid) w.plan μ
      (out.volume w.T w.plan.base hs.length) (2 * out.size)
        ln out.next out.paid out.winner.isSome := by
    refine ⟨y.active,y.paid,y.history,y.contract,y.labels,?_⟩
    unfold serialBudget Ending.volume
    omega
  obtain ⟨a,⟨_,h⟩,t,b⟩ := recorded_full g u s m le_rfl (s.storage r)
  obtain ⟨_,f⟩ := Scalar.Causal.exists_of_exact (physical g u k)
  obtain ⟨_,rfl,rfl⟩ := f.unique h (.id ..)
  exact ⟨_,f,narrow_code g t f,b⟩

end Station

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

