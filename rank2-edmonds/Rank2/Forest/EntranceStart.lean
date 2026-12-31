import Rank2.Forest.EntranceLog
import Rank2.Forest.Retain

/-! Build the dense projected base once. Future updates access its
individual rows and never recompute whole projected corrections. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Internal Circuit Run Code
open scoped Classical

namespace Forecast
variable {A : Wire} {m p w h : ℕ} {K : Type} [Field K] [DecidableEq K] {g : Gauge K}
    {Y : Memory m p} {C : Mid m K} {R : EntryTable m p K} {v u : Probe p K}
    {q : Reader A (Key m (Channel p) Unit)} {x : A K}

def compute (Y : Memory m p) (q : Reader A (Key m (Channel p) Unit)) :=
  create Y.cover.parent (fun i j => q (.core i j)) (fun i _ => q (.terminal i Board.live))

def table (Y : Memory m p) (C : Mid m K) (R : EntryTable m p K) (v : Probe p K) :=
  PredictionCode.measured Y.cover.parent C (R*v) (levels m)

theorem computed (Y : Memory m p) (hq : Supplies g q x (Board.place C R v u).read w h)
    (hw : 1 ≤ w) :
    Cost g (compute Y q) x (table Y C R v) (cost m w) (high m h) :=
  created _ (fun i j => hq (.core i j)) (fun i _ => hq (.terminal i Board.live)) hw

theorem increases (m h : ℕ) : h ≤ high m h := by unfold high;omega

end Forecast

namespace EntranceLog
variable {m n p c h : ℕ} {K : Type} [Field K] [DecidableEq K] {g : Gauge K}
    {A : Wire} {x : A K} {B : Berth m p} {v : Probe p K} {r : EntranceLog n B}
    {C : Mid m K} {R : EntryTable m p K} {L : Matrix (Fin n) (Line m) K}
    {q : Reader A (Key m (Channel p) Unit)} {f : Bank A (Fin n) (Line m)}

/-- Project the dense base before the archive search. Even an unsuccessful
search can then pay for its quadratic auxiliary tables. -/
def stage {I : Type} {D : Wire} (p : Code A D) (s : Select A I) :
    Flow A (fun _ : I => D) :=
  .keep p (((Flow.after .fst s).save .snd).bind fun i => .send i .fst)

theorem staged {I : Type} {D : Wire} {p : Code A D} {s : Select A I}
    {P : I → Prop} {d : D K} {t u v w : ℕ} (hs : Selects g s x P t u)
    (hp : Meets (p.run (height g) x) d v w) :
    Arrives g (stage p s) x (fun i y => P i ∧ y = d) (t+v) (max u w) := by
  have ha : Meets ((Code.fst (A:=A) (B:=D)).run (height g) (x,d)) x 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have hb : Meets ((Code.snd (A:=A) (B:=D)).run (height g) (x,d)) d 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  unfold stage
  rw [show t+v = v+(0+t+0) by omega, show max u w = max w (max (max 0 u) 0) by omega]
  refine Arrives.keep hp (Arrives.bind ((Arrives.after ha hs).save hb) ?_)
  rintro i ⟨y,a⟩ ⟨hy,hi,_⟩
  exact Arrives.send (y:=y) ⟨rfl,le_rfl,le_rfl⟩ ⟨hi,hy⟩

def openLog (B : Berth m p) (q : Reader A (Key m (Channel p) Unit))
    (f : Bank A (Fin n) (Line m)) :
    Flow A (fun _ : EntranceLog n B => Mat (Line m) (Line m)) :=
  .keep (Forecast.compute B.state q)
    (stage (.matrix (Forecast.project B.state.cover
        (fun i j => .seq .fst (q (.core i j))) .snd))
      (launch B (fun i => .seq .fst (q i)) (Bank.pull .fst f) .snd))

def work (m n p : ℕ) :=
  Forecast.cost m 4 + (launchW m n p + matCost (m*2) (m*2) 20)

def peak (m h : ℕ) :=
  let t := Forecast.high m h
  max t (max (launchH t) (4*t+7))

def Label (g : Gauge K) (c h : ℕ) (L : Matrix (Fin n) (Line m) K)
    (C : Mid m K) (R : EntryTable m p K) (v : Probe p K)
    (r : EntranceLog n B) (M : Mat (Line m) (Line m) K) :=
  Valid g c L C R v r ∧ Matrix.of M = C*r.home.state.forest.Q C (R*v) ∧
    Small g (4*Forecast.high m h+7) (Matrix.of M)

theorem opened (hb : B.Safe g c C R v) (hq : Supplies g q x (Board.place C R v v).read 4 h)
    (hf : Delivers g f x L 4 h) (hh : 2 ≤ h) :
    Arrives g (openLog B q f) x (Label g c h L C R v)
      (work m n p) (peak m h) := by
  let Y := B.state
  let T := Forecast.Rows m
  let y := Forecast.table Y C R v
  let t := Forecast.high m h
  have ht := Forecast.increases m h
  have he := Forecast.computed Y hq (by decide)
  have hu : Cost g (Code.snd (A := A) (B := T)) (x,y) y 0 t := Cost.snd x he.low
  have ha : Meets ((Code.fst (A := A) (B := T)).run (height g) (x,y)) x 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have hw : Supplies g (fun i => .seq .fst (q i)) (A := Both A T) (x,y)
      (Board.place C R v v).read 4 t :=
    fun i => (Gives.seq ha (hq i)).weaken (by decide) (by unfold t;omega)
  have hl := launched hb hw ((hf.before (B := T) y).weaken le_rfl ht) hu (hh.trans ht)
  have hp := Forecast.projected (hF := Y.cover) hb.prepared.valid hu
    (q := fun i j => .seq .fst (q (.core i j))) (M := C) (w := 4)
    (fun i j => hw (.core i j))
  have hm := hp.pack
  rw [show Fintype.card (Line m) = m*2 by simp [Line]] at hm
  unfold openLog work peak
  refine Arrives.keep he.run ((staged hl hm).change ?_)
  rintro r M ⟨hr,rfl⟩
  exact ⟨hr,rfl,hp.small⟩

end EntranceLog
end Rank2.Forest
