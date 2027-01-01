import FastLDMI.MM.Principal
import FastLDMI.MM.ReportCount

/-! Principal-pivot implementation, including the singularity decision.
The matrix output on a failed test has no mathematical specification. -/

namespace FastLDMI.MM.Schur
open Matrix LDMI Expr

variable {F : Type} [Field F] [DecidableEq F] {m h : ℕ}

def mixRows (flip : Bool) : Expr F (Sq F m × Flags m) (Sq F m) :=
  let test : Expr F (((Sq F m × Flags m) × Fin m) × Fin m) Bool :=
    snd.up.up.read snd.up
  let delta := (same (A := ((Sq F m × Flags m) × Fin m) × Fin m) (F := F) snd.up snd).pick one zero
  let a := cell (A := ((Sq F m × Flags m) × Fin m) × Fin m) fst.up.up snd.up snd
  matrix <| if flip then test.pick delta a else test.pick a delta

def conclude (hm : m ≤ width h) :
    Expr F ((Sq F m × Sq F m) × Sq F m) (Bool × Sq F m) :=
  let ok := ((snd.multiply fst.left (width_pos h) hm hm hm).pipe diagonal).pipe allBits
  let B := fst.right.multiply snd (width_pos h) hm hm hm
  ok.pair B

def pivotStep (hm : m ≤ width h) :
    Expr F (Frame h × Sq F m × Sq F m) (Bool × Sq F m) :=
  let G := (fst.pair snd.left).pipe (solution m m h)
  (snd.pair G).pipe (conclude hm)

def pivotEntry : Entry F (Sq F m × Flags m) (Bool × Sq F m) m m :=
  fun _ hm _ =>
    (fst.pair (snd.pipe ((mixRows false).pair (mixRows true)))).pipe (pivotStep hm)

def principal (s : Seed) (b : Flags m) (A : Sq F m) : Result (Bool × Sq F m) :=
  launch s pivotEntry (A,b)

theorem first_val (b : Flags m) (A : Sq F m) :
    (mixRows false).val (A,b) = coordinates b A := by
  ext i j
  change (if b i then A i j else if decide (i = j) then 1 else 0) = _
  simp [coordinates,Matrix.one_apply]

theorem second_val (b : Flags m) (A : Sq F m) :
    (mixRows true).val (A,b) = partners b A := by
  ext i j
  change (if b i then (if decide (i = j) then 1 else 0) else A i j) = _
  simp [partners,Matrix.one_apply]

structure PivotResult (A : Sq F m) (b : Flags m) (z : Bool × Sq F m) : Prop where
  regular : z.1 = true ↔ Reg A (mask b)
  swap : z.1 = true → LDMI.Pivot A (mask b) z.2
  alternating : Alt A → z.1 = true → Alt z.2
  inverse : Alt A → z.1 = true → PrincipalInverse A (mask b) z.2

theorem conclude_valid (hm : m ≤ width h) {A G : Sq F m} {b : Flags m}
    (g : Profile (coordinates b A) G) :
    PivotResult A b ((conclude hm).val ((coordinates b A,partners b A),G)) := by
  let out := (conclude hm).val ((coordinates b A,partners b A),G)
  have reg : out.1 = true ↔ Reg A (mask b) :=
    (all_val (F := F) (diagonalBits (G * coordinates b A))).trans g.full
  have sw : out.1 = true → LDMI.Pivot A (mask b) out.2 :=
    fun hz => pivot_of_inverse ((regular_iff g).mp (reg.mp hz))
  have alt : Alt A → out.1 = true → Alt out.2 :=
    fun a hz => pivot_alt a (reg.mp hz) (sw hz)
  exact ⟨reg,sw,alt,fun a hz => principal_inverse a (alt a hz) (sw hz)⟩

theorem pivotEntry_valid (hm hm' : m ≤ width h) (d : Frame h) (A : Sq F m) (b : Flags m) :
    PivotResult A b ((pivotEntry h hm hm').val (d,A,b)) := by
  change PivotResult A b ((pivotStep hm).val (d,(mixRows false).val (A,b),(mixRows true).val (A,b)))
  rw [first_val,second_val]
  exact conclude_valid hm (solution_profile hm hm d (coordinates b A))

theorem principal_valid {s : Seed} (hs : Good s) (b : Flags m) (A : Sq F m) :
    PivotResult A b (principal s b A).value := by
  rw [principal,launch_eq hs]
  exact pivotEntry_valid (fits m m).1 (fits m m).2.1 _ _ _

def pivotTime (s : Seed) (F : Type) [Field F] (m h : ℕ) :=
  50 + solveTime s F m m h + 2*plan m m 53 +
    2*s.work F (width h) m m m + loopCost m 15 + loopCost m 9

theorem mixRows_work (s : Seed) (flip : Bool) :
    (mixRows (F := F) (m := m) flip).work s = plan m m 53 := by
  cases flip <;> rfl

theorem conclude_work (s : Seed) (hm : m ≤ width h) :
    (conclude (F := F) hm).work s =
      31 + 2*s.work F (width h) m m m + loopCost m 15 + loopCost m 9 := by
  simp only [conclude, left, right, pair_work, pipe_work, multiply_work, diagonal_work,
    all_work, fst_work, snd_work]
  omega

theorem pivotStep_work (s : Seed) (hm : m ≤ width h) :
    (pivotStep (F := F) hm).work s =
      42 + solveTime s F m m h + 2*s.work F (width h) m m m +
        loopCost m 15 + loopCost m 9 := by
  simp only [pivotStep, left, pair_work, pipe_work, solution_work, conclude_work, fst_work, snd_work]
  omega

theorem pivotEntry_work (s : Seed) (hm hm' : m ≤ width h) :
    (pivotEntry (F := F) h hm hm').work s = pivotTime s F m h := by
  simp only [pivotEntry, pivotTime, pair_work, pipe_work, mixRows_work, pivotStep_work,
    fst_work, snd_work]
  omega

theorem principal_cost {s : Seed} (hs : Good s) (b : Flags m) (A : Sq F m) :
    (principal s b A).cost = 13 + 27*depth m m + pivotTime s F m (depth m m) := by
  simp only [principal, launch_eq hs, pivotEntry_work]

end FastLDMI.MM.Schur
