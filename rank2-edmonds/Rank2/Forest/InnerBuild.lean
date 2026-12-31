import Rank2.Forest.InnerDefect
import Rank2.Forest.Retain

/-! Run the constructive connected solver and translate its answer
into scalar coordinates for a persistent certificate. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Inner
open Internal Circuit Transfer Pencil Run Code Forecast Polynomial

variable {k d h c w M N W F G : ℕ} {K : Type} [Field K] [DecidableEq K]
    {g : Gauge K} {C : Mid k K} {b : Right k K} {T : FullTree k}
    {z : Fin d → K} {x : Fin k → K} {p : Kit k}
    {q : Internal.Solver d k} {P : ℕ[X]}

def Result (T : FullTree k) (C : Mid k K) (b : Right k K) (s : Defect k) (x : Fin k → K) :=
  ∃ S, Resolves C (scales x) S ∧ Bridge.Safe T (advance C S) (moveR C S b) ∧
    Valid T (advance C S) (moveR C S b) s

def inspect (T : FullTree k) (p : Kit k) :
    Flow (Moving k) (fun _ : Defect k => Point k) :=
  ((Flow.after (move p) (locate T)).save .snd).bind fun s => .send s .fst

theorem inspect_ok (hC : Small g h C) (hb : Small g h b) (hh : 2 ≤ h)
    (hx : Stage.Bounded g h x) (hp : Works p M N W F G) (ha : Bridge.Answer T C b x) :
    Arrives g (inspect T p) ((C,b),x) (fun s y => y = x ∧ Result T C b s y)
      (work k M N W + findW k) (findH k (peak M N F G h)) := by
  obtain ⟨_,S,hS,hs,hv⟩ := ha
  have hm := move_ok hC hb hh hx hp hS
  have he := located hm.low.1 hm.low.2 hs hv
  have hr := Arrives.after hm.run he
  have hh' : peak M N F G h ≤ findH k (peak M N F G h) := by
    unfold findH Sample.peak Forecast.high
    omega
  refine (Arrives.bind (v := 0) (b := 0)
    (hr.save (p := .snd) (d := x) ⟨rfl,le_rfl,le_rfl⟩) ?_).weaken (by omega) (by omega)
  rintro s ⟨u,v⟩ ⟨hu,hd,_⟩
  change u = x at hu
  subst u
  exact Arrives.send ⟨rfl,le_rfl,le_rfl⟩ ⟨rfl,S,hS,hs,hd⟩

def construct (T : FullTree k) (p : Kit k) (q : Internal.Solver d k) :
    Flow (Feed d k) (fun _ : Defect k => Point k) :=
  .keep ((feed d T).seq q)
    (.after (.pair (.seq .fst .snd) (.seq .snd .snd)) (inspect T p))

def constructW (k M N W w : ℕ) := feedW k+w + (work k M N W+findW k)
def constructH (k d M N F G c h : ℕ) (P : ℕ[X]) :=
  high k h + P.eval (c+high k h+d+k) + findH k (peak M N F G (h+4*c+20))

theorem construct_ok (hC : Small g h C) (hb : Small g h b) (hz : Stage.Alphabet g c z)
    (hs : Bridge.Safe T C b) (hn : ¬ Vanishes (T.predicted C b) C b (Support.all k) 0)
    (hp : Works p M N W F G) (hq : Internal.Correct q w P) :
    Arrives g (construct T p q) (z,C,b) (fun s x =>
      Stage.Bounded g (4*c+20) x ∧ Result T C b s x)
      (constructW k M N W w) (constructH k d M N F G c h P) := by
  obtain ⟨x,hx,hb',ha⟩ := answered hq hz hC hb hs hn
  have h' : h ≤ h+4*c+20 := by omega
  have hf := inspect_ok (fun i j => (hC i j).trans h') (fun i j => (hb i j).trans h')
    (by omega) (fun i => (hb' i).trans (by omega)) hp ha
  have ht : Meets ((.pair (.seq .fst .snd) (.seq .snd .snd) :
      Code (Both (Feed d k) (Both Flag (Point k))) (Moving k)).run (height g)
      ((z,C,b),true,x)) ((C,b),x) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have hh := hf.change (Q := fun s y => Stage.Bounded g (4*c+20) y ∧ Result T C b s y)
    (fun s y he => ⟨he.1.symm ▸ hb',he.2⟩)
  exact (Arrives.keep hx (Arrives.after ht hh)).weaken (by unfold constructW; omega)
    (by unfold constructH; omega)

end Rank2.Forest.Inner
