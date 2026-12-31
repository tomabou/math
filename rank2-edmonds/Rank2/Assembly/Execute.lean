import Rank2.Assembly.Measure
import Rank2.Assembly.Compose
import Rank2.Gap

/-! From a gap reduction to an actual ranked state, with a measured
numerical rank. Alphabet and point are stored separately. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Assembly
open Matrix Run Pencil Compress

variable {K L : Type} [Field K] [Field L] {n p m d w v i j k b h C G : ℕ}
    {a : Data n p m K} {B : Basic m K} {s : Support m} {g : Gauge K}
open Recovery Elim Polynomial
attribute [local irreducible] Pencil.rank

abbrev Carry (d m : ℕ) := Both (Point d) (Point m)
abbrev Check (d m : ℕ) := Trial (side m) (side m) m (Carry d m)
abbrev Round (d m : ℕ) := State (side m) (side m) m (Carry d m)
abbrev Input (d m : ℕ) := Both (Instance m) (Both (Mask m) (Carry d m))
abbrev Inspect (m : ℕ) := Solve (Fin (side m)) (Fin (side m))
abbrev Pass (d m : ℕ) := Stage d (side m) (side m) m
def Inspects (f : Inspect m) (v G : ℕ) :=
  Gauss f v (4*(4*width m)) (G*(4*(4*width m)))

def exchange : Code (Input d m) (SearchInput d (side m) (side m) m) :=
  .pair (.seq .snd (.seq .snd .fst))
    (.pair .fst (.pair (.seq .snd .fst) (.seq .snd (.seq .snd .snd))))

def execute (p : Pass d m) (f : Inspect m) : Check d m :=
  (exchange.seq p).keep (.pair
    (.seq (.pair (.seq .fst .fst) (.pair (.seq .fst (.seq .snd .fst)) .snd)) (score f))
    (.pair (.seq .fst (.seq .snd (.seq .snd .fst))) .snd))

def increment (P : ℕ[X]) (b d m : ℕ) := P.eval (b+d+m)
def passH (P : ℕ[X]) (m d G b h : ℕ) :=
  P.eval (b+d+m+h) + scoreH m G b (h + increment P b d m)

theorem zero_close (a : Data n p m K) (s : Support m) :
    Stage.Close a s (fun _ => 0) (2*m) := by
  unfold Stage.Close
  unfold numeric
  have hz : atPoint a s (fun _ => 0) = base a := by
    ext i j
    simp [atPoint,base]
  rw [hz]
  unfold Pencil.rank fracRank
  rw [symbolic_formula]
  refine (rank_sum_le _ _).trans (Nat.add_le_add ?_ ?_)
  · exact (rank_map _ _).le
  · apply (rank_mul_le_left _ _).trans
    simpa [Nat.mul_comm] using rank_le_card_width ((u a).map (liftHom m K) *
        scales (generic s K))

variable {z : Fin d → K} {t : Fin m → K} {P : ℕ[X]} {f : Inspect m} {q : Pass d m}
    [DecidableEq K]

theorem execute_ok (hq : Stage.Achieves q i 0 w P) (hf : Inspects f v G)
    (hb : InputBound g b (instanceOf B)) (hz : Stage.Alphabet g b z)
    (ht : Stage.Bounded g h t) (hi : Stage.Close (instanceOf B) s t i) :
    let a := instanceOf B
    ∃ t' : Fin m → K, Meets ((execute q f).run (height g) (a,s,z,t))
      (Pencil.rank a s,z,t') (w+scoreW m v) (passH P m d G b h) ∧
      Stage.Bounded g (h+increment P b d m) t' ∧ numeric a s t' = Pencil.rank a s := by
  let a := instanceOf B
  obtain ⟨t',hr,ht',hi'⟩ := hq K g b h z a s t hz hb ht hi
  have he : numeric a s t' = Pencil.rank a s :=
    Nat.le_antisymm (numeric_le _ _ _) (by simpa [Stage.Close] using hi')
  refine ⟨t',?_,ht',he⟩
  have hc := score_ok hf hb ht' s
  change Meets _ (numeric a s t') _ _ at hc
  rw [he] at hc
  have hh : Meets ((exchange : Code (Input d m) _).run (height g) (a,s,z,t))
      (z,a,s,t) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  let W := Both (Input d m) (Point m)
  let x : W K := ((a,s,z,t),t')
  have h₁ : Meets ((.pair (.seq .fst .fst) (.pair (.seq .fst (.seq .snd .fst)) .snd) :
      Code W (Query m)).run (height g) x) (a,s,t') 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have h₂ : Meets ((.pair (.seq .fst (.seq .snd (.seq .snd .fst))) .snd :
      Code W (Carry d m)).run (height g) x) (z,t') 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  exact (Code.keep_meets (Code.seq_meets hh hr)
    (Code.pair_meets (Code.seq_meets h₁ hc) h₂)).weaken
      (by omega) (by unfold passH increment scoreH; omega)

end Rank2.Assembly
