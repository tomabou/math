import Rank2.UniformForest.Layout

/-! Preparation of the terminal-panel query. Every array is obtained
using a fixed number of linear passes apart from the BFS dictionaries.
The labels obtained here can be consumed before the later tests. -/
set_option autoImplicit false
namespace Rank2.UniformForest
open UniformDense (Post Same tick pass fill fillW fill_ok)
variable {α β : Type} {n m p q k t w b u : ℕ}

open Forest
variable {Y : Memory m p}

open Forest.Bfs
variable {J : Journal Y} {P : Draft J} {z : P.Report} {a : Fin m → Fin 2}
    {d : Sheet m} {r : P.Nodes} {v : Fin m}

open Circuit
variable {B D W : Support m}
variable {e : Notes m p} {j : Bits m} {S : Y.Stamps} {c : Y.nodes → Bool}
variable {O : Memory m p} {H : Tracks O Y} {T : Finset Y.nodes}
namespace Step

def scan (x : Input m p) : Run (ScanResult m p) :=
  pass (x.mail.post x.previous.notes) fun t =>
  pass (Scan.prepare x.previous.heads t.1 x.join) fun y =>
  pass (Scan.observe y) fun f =>
  pass (Before.arrange
    ⟨x.origin,x.previous.heads,x.banked,x.changed,f.ticket,f.advice⟩) fun q =>
    .step ⟨t.1,t.2,f,q⟩ 32

def scanW (m : ℕ) :=
  128*(m+1) + 4 + (fillW m 96 + 4 + (Scan.observeW m + 4 + (640*(m+1) + 4 + 32)))

variable {x : Input m p} {t : ScanResult m p}

theorem scan_ok (h : Ready H T P x) : Post (scan x) (scanW m) 0 (Reached H T P) := by
  obtain ⟨g,hc,hg,he⟩ := h.posted
  have hm := Mail.post_ok h.current.notes hg hc
  rw [he] at hm
  refine hm.pass (b':=0) (w':=_) ?_
  rintro ⟨s,b⟩ ⟨hs,hb⟩
  refine (Scan.prepare_ok h.current.heads hs h.join P.extendsOld).pass (b':=0) (w':=_) ?_
  intro y hy
  refine (Scan.observe_ok y).pass (b':=0) (w':=_) ?_
  intro f hf
  rw [hy] at hf
  have hd := h.routed.decoded hf
  let v := Before.mk x.origin x.previous.heads x.banked x.changed f.ticket f.advice
  have hr : v.Correct H T P :=
    ⟨h.origin,h.current.heads,h.banked,h.changed,hd.1,fun r => hd.2 r.val⟩
  exact (Before.arrange_ok hr).pass (b':=0) (w':=32)
    fun q hq => ⟨⟨hs,hb,hd,hq⟩,le_rfl,le_rfl⟩

structure ReportsAt (m p : ℕ) where
  report : Reports m p
  pin : Vector (Fin 2) m

def FeedbackAt (x : Input m p) (t : ScanResult m p) (l : ReportsAt m p) : Feedback m p :=
  ⟨x.live,t.frozen,l.report,l.pin⟩

def finish (x : Input m p) (t : ScanResult m p) (l : ReportsAt m p) : Run (Layout m p) :=
  pass ((FeedbackAt x t l).events t.frames) fun e =>
  pass (e.rebuild x.previous.heads) fun y =>
  pass (conserve x.previous.heads t.posted l.report t.frames) fun s =>
    .step ⟨y,s⟩ 16

structure Reported (z : P.Report) (a : Fin m → Fin 2) (l : ReportsAt m p) : Prop where
  report : Filed z l.report
  pin : ∀ v, l.pin.get v = a v

def finishW (m : ℕ) :=
  fillW m 8 + 4 + 12 + 4 + (Events.rebuildW m + 4 + (fillW m 96 + 4 + 16))

theorem finish_ok {l : ReportsAt m p} (h : Ready H T P x)
    (hr : Reached H T P t) (hl : Reported z a l) :
    Post (finish x t l) (finishW m) 0 (Installed (Draft.contract z a)) := by
  have hh : (FeedbackAt x t l).Correct z a := ⟨h.live,hr.frozen,hl.report,hl.pin⟩
  refine (Feedback.events_ok hh hr.decoded).pass (b':=0) (w':=_) ?_
  intro e he
  refine (Events.rebuild_ok h.current.heads he).pass (b':=0) (w':=_) ?_
  intro y hy
  exact (conserve_ok h.current.heads hr.posted hl.report hr.decoded a).pass
    (b':=0) (w':=16) fun s hs => ⟨⟨hy,hs⟩,le_rfl,le_rfl⟩

end Step
end Rank2.UniformForest
