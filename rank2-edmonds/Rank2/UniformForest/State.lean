import Rank2.UniformForest.Conserve

/-! A compact representation of the entire logical memory used by
the forest controller. Only proof obligations mention the large
abstract label. The two runtime payloads are indexed vectors. -/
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

structure State (m p : ℕ) where
  saved : Saved m p
  notes : Notes m p
  coded : Coded (Y:=saved.model) saved.model.stamp notes

namespace State

noncomputable def model (s : State m p) := s.saved.model

@[macro_inline] def bundle (d : Sheet m) (e : Notes m p)
    (hp : Plain Y) (hd : Describes d Y) (he : Coded (Y:=Y) Y.stamp e) :
    State m p :=
  ⟨Saved.ofRaw d Y hp hd,e,by
    have hx := Saved.model_ofRaw d Y hp hd
    exact (show Coded (Y:=(Saved.ofRaw d Y hp hd).model) _ e by rw [hx]; exact he)⟩

@[simp] theorem model_bundle (hp : Plain Y) (hd : Describes d Y)
    (he : Coded (Y:=Y) Y.stamp e) :
    (bundle d e hp hd he).model = Y := Saved.model_ofRaw d Y hp hd

def empty (m p : ℕ) : Run (State m p) :=
  let t := fill (n:=m) fun _ => Run.step (Note.empty (m:=m) (p:=p)) 2
  ⟨bundle ⟨none⟩ t.val (plain_empty m p) (Saved.empty_sheet m p) (fun i => nomatch i),
    t.work+8,t.peak⟩

theorem empty_ok (m p : ℕ) :
    Post (empty m p) (32*(m+1)) 0 (fun s => s.model = Memory.empty m p) := by
  have h := fill_ok (n:=m) (f:=fun _ => Run.step (Note.empty (m:=m) (p:=p)) 2) (w:=2) (b:=0)
    (P:=fun _ _ => True) (fun _ => ⟨trivial,le_rfl,le_rfl⟩)
  refine ⟨model_bundle (plain_empty m p) (Saved.empty_sheet m p) (fun i => nomatch i),
    Nat.add_le_add_right h.work 8 |>.trans ?_,h.peak⟩
  unfold fillW
  omega

end State

structure Feedback (m p : ℕ) where
  live : Bits m
  blocked : Bits m
  report : Reports m p
  pin : Vector (Fin 2) m

structure Feedback.Correct (u : Feedback m p) (z : P.Report) (a : Fin m → Fin 2) : Prop where
  live : ∀ v, u.live.get v = P.D v
  blocked : Named Y J.frozen u.blocked
  report : Filed z u.report
  pin : ∀ v, u.pin.get v = a v

namespace Feedback

def events (u : Feedback m p) (f : Scan.Frames m) : Run (Events m) :=
  pass (fill fun v => .step (u.report.get v).isNone 8) fun ok =>
    .step ⟨u.live,f.ticket,f.advice,u.blocked,ok,u.pin⟩ 12

theorem events_ok {u : Feedback m p} {f : Scan.Frames m} (hu : u.Correct z a)
    (hf : Decoded P f) :
    Post (events u f) (fillW m 8+4+12) 0 (fun t => t.Observed z a) := by
  refine (fill_ok (f:=fun v => Run.step (u.report.get v).isNone 8)
    (w:=8) (b:=0) (P:=fun v t => t=(u.report.get v).isNone)
    (fun _ => ⟨rfl,le_rfl,le_rfl⟩)).pass (w':=12) (b':=0) ?_
  intro ok h
  exact ⟨⟨hu.live,hf.1,fun r => hf.2 r.val,hu.blocked,
    fun r => (h r.val).trans (hu.report r).blank,hu.pin⟩,le_rfl,le_rfl⟩

end Feedback

end Rank2.UniformForest
