import NR53.InitLabRatePhysical
import NR53.ArchiveCost

/-! Each strict increase of a control value begins at the first position returned by a binary search for that value. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look.ScanEnv.Initial.Rates
open Finset Classical Skew Skew.Hubs Wedge
open Phys Phys.Bands Phys.Uncut Phys.Uncut.Timeline Phys.Uncut.Timeline.Track
open Reserve Reserve.Strand OrderTree
variable {F X Y : Type} [Field F] [DecidableEq F]
  {I : Type*} {T : I → ℝ} {r : I → X} {n m i j k t d : ℕ}
  {U H : Type} [Fintype U] {D : Family F (Fin n) U}
  {R : Hubs D H} {x old : Cabinet F} {P : H → FamilyOut F (Fin n)}
  {w : Look R x P} {v : Look w.peel.hubs (hopBack x) w.peel.parts}
  {A B : PriceIndex} {e : Reserve.Shelf} {s : Finset (Fin n)}
open Alarm.Segments

def span (p : Change) := 8*p.1.1.2+3
def threshold (z : Prepared) (k j : ℕ) := !decide (zone z j < k)
def boundary (z : Prepared) (k : ℕ) := Archive.cut z.1.1.1.1 (threshold z k)
def edges (z : Prepared) := tab 0 (span z.1) (boundary z)

theorem Valid.jump {p : Change} (h : Valid p) (u : i < p.1.1.1)
    (t : i = 0 ∨ zone (prepare p) (i-1) < zone (prepare p) i) :
    ∃ j < span p, edges (prepare p) j = i := by
  have l : zone (prepare p) i < span p := Nat.lt_succ_of_le (h.sorted.limit i u)
  refine ⟨_,l,(tab_in _ _ l).trans ?_⟩
  apply Archive.Split.exact
  refine ⟨u.le,?_,?_⟩
  · intro j a
    have g := (h.sorted.inc j (i-1) (by omega) (by omega)).trans_lt (t.resolve_left (by omega))
    simp only [threshold,g,decide_true,Bool.not_true]
  intro j a b
  have g := (h.sorted.inc i j a b).not_gt
  simp [threshold,g]

theorem fixed_span {p : X → Change} (h : Fixed F p) :
    Fixed F (fun x => span (p x)) :=
  ((Fixed.num 8).times h.fst.fst.snd).inc (.num 3)

set_option maxHeartbeats 750000 in
theorem paid_boundary (a : I → Prepared × ℕ) :
    Paid F a (fun i => boundary (a i).1 (a i).2)
      (fun i => (logFactor (a i).1.1.1.1.1:ℝ)) := by
  have z := Fixed.var (F:=F) (X:=Prepared × ℕ)
  have w := Fixed.var (F:=F) (X:=(Prepared × ℕ) × ℕ)
  exact Archive.pay_cut (m:=fun x : Prepared × ℕ => x.1.1.1.1.1)
    (p:=fun x : Prepared × ℕ => threshold x.1 x.2) a z.fst.fst.fst.fst.fst
    ((fixed_zone w.fst.fst w.snd).lt w.fst.snd).neg

theorem paid_edges (a : I → Prepared) (h : Budget T)
    (b : ∀ i, (span (a i).1:ℝ)*logFactor (a i).1.1.1.1 ≤ T i) :
    Paid F a (fun i => edges (a i)) T := by
  let M := fun i => span (a i).1
  let U := fun i => (logFactor (a i).1.1.1.1:ℝ)
  have q : Budget U := fun i => Nat.one_le_cast.mpr (logFactor_pos _)
  apply Paid.tabulate (n:=M) (f:=fun i => boundary (a i)) h q 1
    (fun i => by simpa using b i) ((fixed_span Fixed.left).paid a h)
    ((Fixed.num 0).paid a h)
  exact paid_boundary (fun i : NR53.Tick M => (a i.1,i.2.val))

end NR53.Front.Look.ScanEnv.Initial.Rates
