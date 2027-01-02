import NR53.MerlinWitness
import NR53.UncutFinalGrid

/-! Projections of the output of the front phase, shared by the continuing and terminating cases. No traversal of the reference time line occurs. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys.Uncut.Timeline.Track.Incremental
open Finset Front Front.Look Front.Look.ScanEnv Front.Look.ScanEnv.Initial
open Front.Archive.Wide Alarm Skew Skew.Hubs Wedge Phys.Bands
open Reserve Reserve.Strand OrderTree Front.Pulse.Journal
variable {F X Y Z : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {a : Track F} {j n m i k s l t d K C N : ℕ} {J : Issuer F}
  {g : Device F} {π : Alarm.Relay.Scan F} {R : Mem Alarm.Relay.State} {δ : ℝ}
  {p : StartCode F} {b : Forward F} {c : BoardCode F}
  {x old : Cabinet F} {U H : Type} [Fintype U] {D : Family F (Fin n) U}
  {L : Hubs D H} {P : H → FamilyOut F (Fin n)} {w : Look L x P}
  {ρ : Fin n → ℕ} {S : Finset ℕ} {base : Mem ℕ} {v : Continuation F}
  {e : Ids} {u : Reserve.Strand.Shears F} {q : Initial.Ledger F}
  {r : Mem F} {h : Mem (Pile F)} {A : PriceIndex}
variable {z : Process F} {o : Recorder F} {f : Rates.Program F} {i₀ : Visit z j}

abbrev OutputPort (F : Type) := (Payload F × Front.Packet F) × ℕ × ArchiveResult F

def ledger_port (F : Type) [Field F] [DecidableEq F] : Code F (After F) (LedgerIn F) :=
  let p : Code F (After F) (Position F) := (.seq .fst (.seq .fst (.seq .fst .fst)))
  let w := (p.seq .snd).seq .fst
  let v := ((w.seq .fst).seq .fst).seq .fst
  let n := p.seq (.seq .fst (.seq .fst (.seq .snd (.seq .fst (.seq .fst (.seq .fst .fst))))))
  let a := (p.seq (.seq .fst (.seq .fst (.seq .fst .fst)))).seq (.seq .snd (.seq .fst .snd))
  let d := (v.seq (.seq .snd (.seq .fst (.seq .fst .fst)))).pair (v.seq (.seq .fst .fst))
  let t : Code F (After F) ℕ := (.seq .fst (.seq .fst (.seq .snd (.seq .snd (.seq .snd .fst)))))
  let q := w.seq (.seq .fst (.seq .snd .fst))
  let h := w.seq (.seq .snd (.seq .fst (.seq .fst .fst)))
  (n.pair ((p.seq (.seq .fst .snd)).pair t)).pair (h.pair (a.pair (d.pair q)))

def Visit.archiveArgs (i : Visit z j) :=
  ledgerAt z.a.wide j i.x z.a.start (scopeOf i.v) i.q

theorem ledger_run (i : Visit z j) (o : Recorder F) (h : Valid z b c) :
    (ledger_port F).run (i.after o) = (i.archiveArgs,0) := by
  simp only [ledger_port,Code.run]
  change (((z.a.wide,j,(z.hist (j+1)).2.1),Front.Archive.now i.x,(thin z.a.start).2,
    scopeOf i.v,i.q),0) = _
  rw [i.elapsed_eq h]
  rfl

def finalArgs (F : Type) [Field F] [DecidableEq F] : Code F (After F) (LastPrices F) :=
  let p : Code F (After F) (Position F) := (.seq .fst (.seq .fst (.seq .fst .fst)))
  let t : Code F (After F) ℕ := (.seq .fst (.seq .fst (.seq .snd (.seq .snd (.seq .snd .fst)))))
  ((p.seq (.seq .snd (.seq .fst (.seq .fst (.seq .fst .fst))))).pair t).pair (.seq .snd .fst)

def Visit.packetArgs (i : Visit z j) : LastPrices F :=
  ((i.v,elapsed i.x),brief (hopBack i.x))

theorem final_args (i : Visit z j) (o : Recorder F) (h : Valid z b c) :
    (finalArgs F).run (i.after o) = (i.packetArgs,0) := by
  simp only [finalArgs,Code.run]
  change (((i.v,(z.hist (j+1)).2.1),brief (hopBack i.x)),0) = _
  rw [i.elapsed_eq h]
  rfl

def lastFrame (F : Type) [Field F] [DecidableEq F] : Code F (After F) (Payload F) :=
  let l : Code F (After F) (Launch F) := (.seq .fst (.seq .fst (.seq .fst (.seq .fst (.seq .fst (.seq .fst (.seq .fst .fst)))))))
  ((l.seq .fst).seq .fst).pair ((l.seq (.seq .fst (.seq .snd .snd))).pair (.seq .snd (.seq .snd (.seq .fst (.seq .snd .snd)))))

def nextIndex (F : Type) [Field F] [DecidableEq F] : Code F (After F) ℕ :=
  .seq (.pair (.seq .fst (.seq .fst (.seq .fst (.seq .fst (.seq .fst .snd))))) (.num 1)) .inc

theorem last_frame (i : Visit z j) (o : Recorder F) (e : j+1 = z.a.stops) :
    (lastFrame F).run (i.after o) = (z.a.media,0) := by
  unfold Track.media
  rw [← e]
  rfl

theorem next_index (i : Visit z j) (o : Recorder F) :
    (nextIndex F).run (i.after o) = (j+1,2) := rfl

/-! A terminal step delivers its compressed record and the requested final packet. The last board and all information supplied to the recorder come from this execution. -/
def Visit.sealed (i : Visit z j) (o : Recorder F) := o.finish.run i.archiveArgs

def publication (a : Track F) (r : ArchiveResult F) : OutputPort F :=
  ((a.media,(thin (conclude a.start)).1),a.stops,r)

def Accurate (a : Track F) (r : ArchiveResult F) :=
  Front.Archive.Wide.Realized r.1 a.start a.wide a.stops r.2

theorem Visit.next_stamp (i : Visit z j) :
    hopBack i.x = z.a.states (j+1) := by rw [i.stamp,Track.state_next]

theorem Visit.final_stamp (i : Visit z j) (h : Timeline.Full J z.a)
    (e : j+1 = z.a.stops) : hopBack i.x = conclude z.a.start :=
  i.next_stamp.trans ((congrArg z.a.states e).trans h.complete)

theorem Visit.realized (i : Visit z j) (o : Recorder F) (e : j+1 = z.a.stops) :
    Accurate z.a (i.sealed o).1 := by
  unfold Accurate
  rw [← e]
  exact (o.completed i.history i.index.counts 0).1

theorem Visit.sealed_le (i : Visit z j) (o : Recorder F) (s : ℕ)
    (e : j+1 = z.a.stops) :
    o.queryTime z.a.wide i.x i.q.1 + (i.sealed o).2 +
        recordCost (i.sealed o).1.1 z.a.stops ≤
      o.fund i.w s j i.q + o.rate z.a.wide*(z.a.wide+1) := by
  rw [← e]
  exact (o.completed i.history i.index.counts s).2

abbrev PacketCode (F : Type) [Field F] [DecidableEq F] :=
  Code F (LastPrices F) (Front.Packet F)

abbrev Publish (F : Type) [Field F] [DecidableEq F] := Code F (After F) (OutputPort F)

def publish (o : Recorder F) (p : PacketCode F) : Publish F :=
  .pair (.pair (lastFrame F) (.seq (finalArgs F) p))
    (.pair (nextIndex F) (.seq (ledger_port F) o.finish))

theorem publish_run (o : Recorder F) (p : PacketCode F) (i : Visit z j)
    (h : Valid z b c) (e : j+1 = z.a.stops) :
    (publish o p).run (i.after o) =
      (((z.a.media,(p.run i.packetArgs).1),z.a.stops,(i.sealed o).1),
        (p.run i.packetArgs).2 + (2 + (i.sealed o).2)) := by
  simp only [publish,Code.run,last_frame i o e,final_args i o h,ledger_run i o h,
    next_index,e,Nat.zero_add,Visit.sealed]

/-! The terminal cost bound includes the actual record size as well as all costs of materializing final prices. -/
def Publishes (o : Recorder F) (p : Publish F) (C : ℕ) : Prop :=
  ∀ {z : Process F} {j : ℕ} (i : Visit z j) {b : Forward F} {c : BoardCode F} {J : Issuer F},
    Valid z b c → Timeline.Full J z.a → j+1 = z.a.stops → ∀ s : ℕ,
      let r := p.run (i.after o)
      ∃ d, r.1 = publication z.a d ∧ Accurate z.a d ∧
        o.queryTime z.a.wide i.x i.q.1 + r.2 + recordCost d.1 z.a.stops ≤
          o.fund i.w s j i.q + (o.rate z.a.wide+C)*(z.a.wide+1)

theorem publish_program (o : Recorder F) : ∃ p C, Publishes o p C := by
  obtain ⟨p,C,r⟩ := packet_program F
  refine ⟨publish o p,C+2,?_⟩
  intro z j i b c J h g e s
  rw [publish_run o p i h e]
  have t : (p.run i.packetArgs).1 = (thin (conclude z.a.start)).1 :=
    (r _).1.trans ((seal_eq i.index).trans
      (congrArg (fun x => (thin x).1) (i.final_stamp g e)))
  have u : (p.run i.packetArgs).2 ≤ C*(z.a.wide+1) := by
    rw [← i.w.state.root.data.length]
    exact (r _).2
  refine ⟨(i.sealed o).1,?_,i.realized o e,?_⟩
  · rw [t]
    rfl
  have v := i.sealed_le o s e
  rw [add_mul,add_mul C]
  omega

end NR53.Phys.Uncut.Timeline.Track.Incremental
