import WLMI.ColorHeight.TimeRound
import WLMI.ThreadBits.SurveyPortal
import WLMI.ThreadBits.LoopJet
import WLMI.ThreadBits.SavedJet
import WLMI.PivotBits.ObservePhase

/-! # Lifting checked adaptive epochs through the actual outer iteration -/
noncomputable section
namespace WLMI.ThreadBits.Digits.LongRun
open History Height LV Model WLMI.Gauss WLMI.PivotBits.Wide
open Twin (tree world)
open RealTime (data blend)
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K}
    {n r l t a b c u j k g m i s d h N w q o f : ℕ}
    {α : Weave.Good K l} {A : Panel.Base K n d}
set_option maxHeartbeats 1100000
set_option maxRecDepth 8192

def partBill (C : Machine K) (n d b : ℕ) :=
  b+d*stepCost C.g (chartCost C.g n d b)

theorem part (hb : PivotBits.Joint C.g (BaseCells A) b)
    {B : Panel.Base K n d} (hs : Saved A m B s) :
    PivotBits.Joint C.g (PartCells B.2) (partBill C n d b) := by
  obtain ⟨_,p,hp,_,hh⟩ := hs
  have hu := (hh.factors hb).mono
    (Nat.add_le_add_left (Nat.mul_le_mul_right (stepCost C.g (chartCost C.g n d b)) hp) b)
  apply hu.sub
  rintro _ (⟨i,j,rfl⟩|⟨i,j,rfl⟩)
  · exact .x i j
  · exact .y i j

def Stored (α : Weave.Good K l) (A : Panel.Base K n d) (m : ℕ) (x : Rounds.Data K n d l) :=
  x.1 = α.val ∧ Saved A m x.2.2.2.1 x.2.2.2.2

variable (W : Menu.Supply n d m h l c) (G : Three.Gear n N h k)

def Ready (C : Machine K) (α : Weave.Good K l) (A : Panel.Base K n d)
    (W : Menu.Supply n d m h l c) (j : ℕ) :=
  ∀ (T : ℕ) (x : Epoch.Launch K n d l), x.1 = α.val →
    Saved A m x.2.2.1.2.1 x.2.2.1.2.2 →
    C.safe j (tree (Menu.program (K:=K) W T))
      ((domainOf (Twin.Proofs.WLMI.Menu.program C.link W T)).repr x)

theorem before (L : Laws C) (R : Scanning.RunsPair C)
    (hb : PivotBits.Joint C.g (BaseCells A) b)
    (hp : partBill C n d b + Scanning.portalCost N h k ≤ j)
    (x : Rounds.Data K n d l) (hs : Stored α A m x) :
    JTrace C j (Rounds.before G d l) ((data C n d l).repr x) := by
  refine JTrace.carry (JTrace.input Rounds.openingCode x
    (Twin.Proofs.WLMI.Rounds.openingCode C.link) (C.free rfl) ?_)
  exact (Scanning.portal L R G l (x.2.2.1,x.2.2.2.1.2,x.2.1) (part hb hs.2)).mono hp

theorem after (hr : Ready C α A W j) (x : Rounds.Blend K n d l) (hs : Stored α A m x.1) :
    JTrace C j (Rounds.after W) ((blend C n d l).repr x) ∧
    ∀ v, Stored α A m (Height.Flow.out (Rounds.after W) x v) := by
  let T := Layer.top n (n+n)
  refine JTrace.saved (C:=C) Rounds.branchCode (Menu.program W T) Rounds.outputCode
    (Twin.Proofs.WLMI.Rounds.branchCode C.link) x (Stored α A m) rfl rfl ?_
  intro v
  have hv := hr T (Rounds.branch x v) hs.1 hs.2
  exact ⟨hv,hs.1,menu_safe T W (Rounds.branch x v) hs.2 α hs.1⟩

theorem rounds (L : Laws C) (R : Scanning.RunsPair C)
    (hb : PivotBits.Joint C.g (BaseCells A) b)
    (hp : partBill C n d b + Scanning.portalCost N h k ≤ j)
    (hr : Ready C α A W j) (x : Rounds.Data K n d l) (hs : Stored α A m x) (p : ℕ) :
    JTrace C j (Rounds.iterate W G p) ((data C n d l).repr x) := by
  refine JTrace.iterate L (Twin.Proofs.WLMI.Rounds.process C.link W G) Rounds.test
    (fun _ => Stored α A m) x hs ?_
  intro i hi y hy
  refine ⟨C.free rfl,JTrace.link L (Twin.Proofs.WLMI.Rounds.before C.link G d l)
    (before G L R hb hp y hy) ?_,?_⟩
  · intro v
    exact (after W hr _ hy).1
  · intro v
    erw [Height.Flow.link]
    exact (after W hr _ hy).2 _

end WLMI.ThreadBits.Digits.LongRun
