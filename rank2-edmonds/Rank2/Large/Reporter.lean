import Rank2.Large.Order
import Rank2.Large.Scale

/-! Recover an actual nonzero generator at a sampled regular point.
The returned row is the numerical local resolvent multiplied by the
incoming row on its left. The generator's address is selected by an
explicit scan of the original compact panel. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large.Reporter
open Matrix Finset Module Run Code Transfer Pencil Polynomial Scheme

variable {m M n w H D b d h c N r : ℕ} {P : ℕ[X]} {T K : Type}
  [Field K] [DecidableEq K] [Fintype T] [Online.Address T] [DecidableEq T] {g : Gauge K}
  {z : Fin d → K} {A : Matrix Unit (Line m) K}
  {C : Matrix (Line m) (Line m) K} {X : Matrix (Line m) T K}

abbrev LineRow (m : ℕ) := Mat Unit (Line m)
abbrev Input (d m : ℕ) (T : Type) := Both (LineRow m) (Tester.Input d m T)
abbrev Sample (d m : ℕ) (T : Type) := Both (Input d m T) (Tester.Sample m)
abbrev Live (d m : ℕ) (T : Type) := Both (Sample d m T) (LineRow m)

def apply (u : Scheme n w H D) (j : Line m) :
    Code (Sample d m T) (LineRow m) :=
  u.applyAt (.seq .fst .fst) (.seq .fst (.seq .snd (.seq .snd .fst)))
    (.atIdx (.seq .snd .snd) j)

def generator : Flow (Live d m T) (LineRow m) (Option T) :=
  ((Detect.scanAll .snd (.seq .fst (.seq .fst (.seq .snd (.seq .snd .snd))))).post
    fun _ => .snd).map (Option.map Prod.snd)

def get (u : Scheme n w H D) : Flow (Sample d m T) (LineRow m) (Option T) :=
  (Detect.scanAll (.seq .fst .fst) (.seq .snd .fst)).bind fun
    | none => .exec (.seq .fst .fst) none
    | some (_,j) => generator.pre (.pair .arg (apply u j))

def report (q : Tester d M r P) (u : Scheme n w H D) :
    Flow (Input d m T) (LineRow m) (Option T) :=
  ((q.find.pre .snd).keep).bind fun _ => get u

def work (r n w N : ℕ) :=
  Tester.cost r n N + Detect.cost 1 n n + 8*w + Detect.cost 1 n N

def base (P : ℕ[X]) (d b h n N : ℕ) := Tester.peak P d b h n N + h + 2

def upper (P : ℕ[X]) (d b h n N H D c : ℕ) :=
  let a := base P d b h n N
  a + Detect.peak n (c+2) a + roof n H D (a+c+2) 8 +
    Detect.peak n (rowB n H D a c+2) h

omit [Fintype T] [Online.Address T] [DecidableEq T] [DecidableEq K] in
theorem signal {Y : Matrix (Line m) (Line m) K} {x : Line m → Fin m → K}
    {S : Finset T} (hs : Reach.Samples C (pick X S) Y x)
    (j : Line m) (hn : (A*Y) () j ≠ 0) :
    regular C (scales (x j)) ∧ A * res C (scales (x j)) * X ≠ 0 := by
  obtain ⟨hr,hx⟩ := hs j
  refine ⟨hr,fun he => hn ?_⟩
  change (A*Y).col j () = 0
  rw [Matrix.col_mul_eq_mulVec_col]
  rcases hx with he'|⟨v,hv⟩
  · rw [he',Matrix.mulVec_zero]; rfl
  · rw [hv,← Matrix.col_mul_eq_mulVec_col,← Matrix.mul_assoc]
    exact congrFun (congrFun he ()) v.val

omit [DecidableEq T] in
theorem generator_ok (z : Fin d → K) (C : Matrix (Line m) (Line m) K)
    (A : Matrix Unit (Line m) K) (Y : Matrix (Line m) (Line m) K) (x : Line m → Fin m → K)
    {B : Matrix Unit (Line m) K} (ha : Small g c B) (hx : Small g h X)
    (hm : m*2 ≤ n) (ht : Fintype.card T ≤ N) (hn : B*X ≠ 0) :
    ∃ j, (B*X) () j ≠ 0 ∧
      Flow.Holds generator (height g) (((A,z,C,X),Y,x),B) B (some j)
        (Detect.cost 1 n N) (Detect.peak n c h) := by
  let s : Live d m T K := (((A,z,C,X),Y,x),B)
  have hb : Reads g (Code.snd : Code (Live d m T) _) s B 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have hp : Reads g (Code.seq .fst (.seq .fst (.seq .snd (.seq .snd .snd))) :
      Code (Live d m T) _) s X 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  obtain ⟨i,j,hj,hw⟩ := Detect.scan_present hb hp ha hx (Fintype.card_unit.le)
    ((line_size _).le.trans hm) ht hn
  cases i
  exact ⟨j,hj,((hw.post (f := fun _ => .snd) hb).map (Option.map Prod.snd)).weaken
    le_rfl (by omega)⟩

set_option maxHeartbeats 700000 in

theorem report_ok (q : Tester d M r P) (u : Scheme n w H D)
    (hz : Stage.Alphabet g b z) (hm : m ≤ M)
    (hc : Small g h C) (hx : Small g h X) (ha : Row.Short g c A)
    (hk : m*2 ≤ n) (hn : n ≤ N) (ht : Fintype.card T ≤ N)
    (hfail : ¬ Reach.Silent A C X) :
    ∃ i y, regular C (scales y) ∧ (A * res C (scales y) * X) () i ≠ 0 ∧
      Row.Short g (rowB n H D (base P d b h n N) c) (A * res C (scales y)) ∧
      Flow.Holds (report q u) (height g) (A,z,C,X) (A * res C (scales y)) (some i)
        (work r n w N) (upper P d b h n N H D c) := by
  obtain ⟨S,Y,x,hY,h₀⟩ := q.find_ok hz hm hc hx hk hn ht
  have hf : Meets ((Code.snd : Code (Input d m T) _).run (height g) (A,z,C,X))
      (z,C,X) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  let s : Sample d m T K := ((A,z,C,X),Y,x)
  let a := base P d b h n N
  have hh : Tester.peak P d b h n N ≤ a := by unfold a base; omega
  have ha' : Reads g (Code.seq .fst .fst : Code (Sample d m T) _) s A 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have hy' : Reads g (Code.seq .snd .fst : Code (Sample d m T) _) s Y 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have hu : A*Y ≠ 0 := fun h => hfail ((hY.test _ _).mp h)
  have hL := (line_size m).le.trans hk
  obtain ⟨j,k,hk',h₁⟩ := Detect.scan_present ha' hy' ha.small (hY.small.mono hh)
    Fintype.card_unit.le hL hL hu
  cases j
  obtain ⟨hr,hk''⟩ := signal hY.samples k hk'
  have hy : Meets ((Code.atIdx (.seq .snd .snd) k : Code (Sample d m T) _).run
      (height g) s) (x k) 2 0 := ⟨rfl,le_rfl,le_rfl⟩
  have hq : Reads g (Code.seq .fst (.seq .snd (.seq .snd .fst)) :
      Code (Sample d m T) _) s C 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  obtain ⟨hshort,h₂⟩ := u.applyAt_ok hy ((hY.bounded k).mono hh) hq
    (hc.mono (by unfold a base; omega)) ha' ha (by unfold a base; omega) hL hr
  obtain ⟨i,hi,h₃⟩ := generator_ok z C A Y x hshort.small hx hk ht hk''
  have hs : Meets ((Code.arg : Code (Sample d m T) _).run (height g) s) s 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  unfold report get
  refine ⟨i,x k,hr,hi,hshort,Flow.Holds.weaken (Flow.Holds.bind (h₀.pre hf).keep
    (Flow.Holds.bind h₁ (h₃.pre (pair_meets hs h₂)))) ?_ ?_⟩
  · unfold work; omega
  · dsimp only [upper]
    unfold a at *
    omega

end Rank2.Large.Reporter
