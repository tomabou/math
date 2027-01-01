import FastLDMI.Blocking.Pipe.Tier.LiteNarrow

/-! Read every slab from its unique subordinate transcript, carrying the ancestor prefix needed to certify all recorded losses. -/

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
theorem recorded (w : Zone I X K) {q : Room w.plan.slot}
    (tr : TrackList w q L hs) (pre : Prefix w.matrix w.sources w.live L)
    (g : Cascade w.matrix w.sources w.plan μ w.ports cap L hs ln)
    (e : Feed w.matrix w.sources L U w.plan μ quota width ln last R₀ win)
    (h : 2 * U.card + width + hs.length ≤ quota) (z : quota ≤ cap) :
    ∃ s out, Roll (train w μ tr) last.log win s ∧ Narrow w μ tr s ∧
      Packed w (capture w μ tr s).2 L hs (capture w μ tr s).1 out ∧
      Ribbon ln.sink ln.first last out := by
  induction g generalizing U width R₀ win with
  | bottom h₀ =>
    cases tr with
    | last _ a =>
      obtain ⟨ms,t⟩ := e.history.transcript Journal.serial
      have y : last.log = ms := t.log
      subst ms
      obtain ⟨_,v,k,r⟩ := retained_base w a μ w.sources (charged_row (c:=w.plan) t)
      exact ⟨_,_,v,k,r,terminal_answers t⟩
  | @push L H hs d v wires g ih =>
    cases tr with
    | next b tr =>
      rw [List.length_cons] at h
      have l : 2 * U.card + width ≤ quota := by omega
      have u := e.congr (c':=w.plan.slab H) rfl rfl
      obtain ⟨ys,a,m⟩ := (u.extend z).ship v wires g.sound (l.trans z)
      have r := m.limit v g.sound u l z
      have t := (m.down v g.sound u.active u.paid (l.trans z)).congr (c':=w.plan) rfl rfl
      have back : Feed w.matrix w.sources (L \ H) (U \ H) w.plan μ quota (grown U H width) d
          a.final.tape.child a.paid win :=
        ⟨t.active,t.paid,t.history,t.contract,t.labels,r.1.2.2.2.2⟩
      have lpre := prefix_chain pre (Memo.earlier v.guide v.scheme)
      obtain ⟨s,out,p,wid,y,t⟩ := ih tr lpre back (grown_le h)
      obtain ⟨s',out',k,short,q,n,f⟩ := packed_row b pre v wires
        g.sound u.paid m (l.trans z) p t
      refine ⟨s',out',k,narrow_next w b tr s' short (by rw [q];exact wid),?_,f⟩
      rw [capture,q]
      obtain ⟨ps,r,a,rfl⟩ := n
      exact .next y r a

end Station

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

