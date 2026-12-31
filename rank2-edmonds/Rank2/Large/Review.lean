import Rank2.Large.Order
import Rank2.Large.Detect

/-! Testing a compact panel against the current measured left
endpoint. The result is either a failing row or a new short
constraint panel. No high intermediate is retained after a pass. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large.Review
open Matrix Finset Module Run Code Polynomial Tester Scheme

variable {d M r m b h u n N w H G f : ℕ} {P : ℕ[X]} {T K I : Type} [Fintype T] [Online.Address T] [Fintype I] [Online.Address I]
  [DecidableEq T] [Field K] [DecidableEq K] {g : Gauge K} {z : Fin d → K}
  {A : Matrix (Line m) T K} {C : Matrix (Line m) (Line m) K} {L : Matrix I (Line m) K}

abbrev Task (d m : ℕ) (I T : Type) := Both (Mat I (Line m)) (Input d m T)
abbrev Mid (d m : ℕ) (I T : Type) := Both (Task d m I T) (Sample m)
abbrev Output (m : ℕ) := Mat (Line m) (Line m)

def oneRow {I T K : Type} (A : Matrix I T K) (i : I) :=
  A.submatrix (fun _ : Unit => i) id

def run (q : Tester d M r P) (e : Scheme n w H G) :
    Flow (Task d m I T) (Output m) (Option I) :=
  ((q.find.pre .snd).keep).bind fun _ =>
    (Detect.scanAll (.seq .fst .fst) (.seq .snd .fst)).bind fun
      | none => .exec (e.normalized (.seq .snd .fst)) none
      | some (i,_) => .exec (.seq .snd .fst) (some i)

def cost (r n N f w : ℕ) := Tester.cost r n N + Detect.cost f n n + 6*w
def peak (P : ℕ[X]) (d b h n N H G : ℕ) :=
  let v := Tester.peak P d b h n N
  v + Detect.peak n h v + roof n H G v 6

def OutputOK (g : Gauge K) (h : ℕ) (L : Matrix I (Line m) K)
    (C : Matrix (Line m) (Line m) K) (A : Matrix (Line m) T K)
    (X : Matrix (Line m) (Line m) K) : Option I → Prop
  | none => Small g h X ∧ ∃ Y, X.mulVecLin.range = ann Y ∧ Reach.TestMatrix C A Y ∧ L*Y = 0
  | some i => ¬ Reach.Silent (oneRow L i) C A


theorem review_ok (q : Tester d M r P) (e : Scheme n w H G) (hs : Reach.Structure)
    (hz : Stage.Alphabet g b z) (hm : m ≤ M)
    (hc : Small g h C) (ha : Small g h A) (hl : Small g u L) (hlive : Reach.Live L)
    (hh : 2 ≤ u) (hu' : u ≤ h) (hk : m*2 ≤ n) (hn : n ≤ N) (ht : Fintype.card T ≤ N)
    (hi : Fintype.card I ≤ f) :
    ∃ X o, OutputOK g (freshBound n u) L C A X o ∧
      Flow.Holds (run q e) (height g) (L,z,C,A) X o (cost r n N f w) (peak P d b h n N H G) := by
  obtain ⟨D,Y,x,hY,hr⟩ := q.find_ok hz hm hc ha hk hn ht
  have hp : Meets ((Code.snd : Code (Task d m I T) _).run (height g) (L,z,C,A))
      (z,C,A) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  let t : Mid d m I T K := ((L,z,C,A),Y,x)
  have hv : Reads g (Code.seq .fst .fst : Code (Mid d m I T) _) t L 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have hu : Reads g (Code.seq .snd .fst : Code (Mid d m I T) _) t Y 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have hc' := (line_size m).le.trans hk
  obtain ⟨o,ho,hw⟩ := Detect.scanAll_ok hv hu (hl.mono hu') hY.small hi hc' hc'
  unfold run
  cases o with
  | none =>
    have hl0 := Detect.missing ho
    have hshort := ann_short hs hlive hY.test hl0 hl hh
    obtain ⟨X,hX,he,hx⟩ := normalized_ok (Done.start e hu hY.small) hc' hc' hshort
    refine ⟨X,none,⟨hx,_,he,hY.test,hl0⟩,Flow.Holds.weaken (Flow.Holds.bind
      (hr.pre hp).keep (Flow.Holds.bind hw (Flow.exec_spec hX.expr.1 _))) ?_ ?_⟩
    · unfold cost; omega
    · simp only [peak,Nat.mul_zero,Nat.zero_add]; omega
  | some v =>
    obtain ⟨i,j⟩ := v
    refine ⟨Y,some i,?_,Flow.Holds.weaken (Flow.Holds.bind
      (hr.pre hp).keep (Flow.Holds.bind hw (Flow.exec_spec hu _))) ?_ ?_⟩
    · intro he
      have hh := (hY.test Unit _).mpr he
      exact ho (congrFun (congrFun hh ()) j)
    · unfold cost; omega
    · unfold peak; dsimp only; omega

end Rank2.Large.Review
