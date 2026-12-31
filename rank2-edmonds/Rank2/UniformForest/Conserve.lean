import Rank2.UniformForest.Control

/-! Decide which inherited certificate to retain at a successor
component. The only old certificate read is selected by one of the
two verified BFS pointers. The unoccupied case uses the local
report at the canonical vertex. -/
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

abbrev Reports (m p : ℕ) := Vector (Option (Receipt m p)) m

def Filed (z : P.Report) (l : Reports m p) :=
  ∀ r : P.Nodes, OrBlank (z r) (l.get r.val)

theorem inherited {A : Support m} (s : Stamp D B (Fin p)) (h : s.locked = true)
    {e : Note m p} (he : Matches s e) (hi : Inside B W) :
    Matches (D:=A) (.inner ((Draft.unlock s h).enlarge hi)) e := by
  cases s with
  | inner =>
    obtain ⟨t,rfl,ht⟩ := he
    exact ⟨t,rfl,ht.enlarge hi⟩
  | _ => contradiction

theorem crossing (s : Stamp D B (Fin p)) {T : Support m} (he : Inside D W)
    {e : Note m p} (hs : Matches s e) (hb : Draft.Beyond T s) :
    Matches (Draft.lift s he hb) e := by
  cases s with
  | outer => exact hs
  | _ => simp [Draft.Beyond,Stamp.edge] at hb

def hand (d : Sheet m) (e : Notes m p) (l : Reports m p) (a : Advice m)
    (v : Fin m) : Note m p :=
  if a.locked.1 then letter e d a.locked.2
  else if a.outer.1 then letter e d a.outer.2
  else Note.own (l.get v)

variable {l : Reports m p}

theorem hand_ok (hu : Describes d Y) (hs : Coded P.S e) (hl : Filed z l) (r : P.Nodes) :
    Matches (Draft.deliver z r) (hand d e l (P.snapshot.index r.val) r.val) := by
  rw [Draft.deliver,hand]
  by_cases hc : (P.snapshot.index r.val).locked.1 = true
  · rw [dite_eq_left hc,ite_eq_left hc,Draft.saved]
    exact inherited _ _ (hs.atOwner hu (P.snapshot.locks r hc)) _
  rw [dite_eq_right hc,ite_eq_right hc]
  by_cases hp : (P.snapshot.index r.val).outer.1 = true
  · rw [dite_eq_left hp,ite_eq_left hp,Draft.pending]
    exact crossing _ _ (hs.atOwner hu (P.snapshot.exterior r hp)) _
  rw [dite_eq_right hp,ite_eq_right hp]
  exact (hl r).own

def assign (d : Sheet m) (e : Notes m p) (l : Reports m p) (f : Scan.Frames m)
    (v : Fin m) : Note m p :=
  let t := (f.ticket.get v).root
  hand d e l (f.advice.get t) t

def Decoded (P : Draft J) (f : Scan.Frames m) :=
  (∀ v, f.ticket.get v = P.snapshot.names v) ∧
    ∀ v, f.advice.get v = P.snapshot.index v

variable {f : Scan.Frames m}

theorem assign_inside (hu : Describes d Y) (hs : Coded P.S e) (hl : Filed z l)
    (hf : Decoded P f) (hv : P.shape r v = true) :
    Matches (Draft.deliver z r) (assign d e l f v) := by
  rw [assign,hf.1]
  have he := (P.snapshot.exact.area r v).mp hv
  simp only [he,hf.2]
  exact hand_ok hu hs hl r

def conserve (d : Sheet m) (e : Notes m p) (l : Reports m p) (f : Scan.Frames m) :
    Run (Notes m p) :=
  fill fun v => .step (assign d e l f v) 96

theorem conserve_ok (hu : Describes d Y) (hs : Coded P.S e) (hl : Filed z l)
    (hf : Decoded P f) (a : Fin m → Fin 2) :
    Post (conserve d e l f) (fillW m 96) 0 (Coded (Y:=Draft.contract z a) (Draft.contract z a).stamp) := by
  refine (fill_ok (f:=fun v => Run.step (assign d e l f v) 96) (w:=96) (b:=0)
    (P:=fun v t => t=assign d e l f v)
    (fun _ => ⟨rfl,le_rfl,le_rfl⟩)).imp ?_
  intro t ht r
  rw [ht]
  exact assign_inside hu hs hl hf (r:=r) (P.tree r).mem

end Rank2.UniformForest
