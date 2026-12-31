import Rank2.Assembly.Delete
import Rank2.Assembly.Format
import Rank2.Extension.Synthesis

/-! One actual rank computation followed, when requested, by all
the failed and successful single-coordinate trials. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Assembly
open Matrix Run Pencil Compress

variable {K L : Type} [Field K] [Field L] {n p m d w v i j k b h C G : ℕ}
    {a : Data n p m K} {B : Basic m K} {s : Support m} {g : Gauge K}
open Extension Recovery Polynomial
attribute [local irreducible] Pencil.rank
variable [DecidableEq K] {P Q H : ℕ[X]} {q u : Pass d m} {f : Inspect m}
    {z : Fin d → K} {w' : ℕ} {full : Bool}

def start (d m : ℕ) : Code (Request d m) (Input d m) :=
  .pair (.seq .snd (Assembly.format m))
    (.pair (.tab fun _ => .flag true) (.pair .fst (.tab fun _ => .lit false)))

def launch (q : Pass d m) (f : Inspect m) : Code (Request d m) (Round d m) :=
  (start d m).seq ((execute q f).keep (.pair (.seq .fst .fst)
    (.pair (.seq .snd .fst) (.pair (.seq .fst (.seq .snd .fst)) (.seq .snd .snd)))))

def todo (full : Bool) (m : ℕ) := if full then List.finRange m else []

def answer (full : Bool) (q u : Pass d m) (f : Inspect m) : Procedure d m :=
  (launch q f).seq ((Code.loop (attempt (execute u f)) (todo full m)).seq
    (.pair (.seq .snd .fst) (.seq .snd (.seq .snd .fst))))

def firstW (m w v : ℕ) := formatW m + 6*m + (w + scoreW m v)
def firstH (P : ℕ[X]) (m d G b : ℕ) := b+5 + passH P m d G (b+5) 2
def answerW (full : Bool) (m w w' v : ℕ) :=
  firstW m w v + (todo full m).length*trialW m w' v
def answerH (P Q H : ℕ[X]) (m d G b : ℕ) :=
  firstH P m d G b + laterH Q H m d G (b+5) (2+increment P (b+5) d m)

theorem start_ok (hB : B.Small g b) (z : Fin d → K) :
    Meets ((start d m).run (height g) (z,B.buf))
      (instanceOf B,Support.all m,z,fun _ => 0) (formatW m+6*m) (b+5) := by
  let x : Request d m K := (z,B.buf)
  have hp : Meets ((.snd : Code (Request d m) _).run (height g) x) B.buf 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have hq : Meets ((.fst : Code (Request d m) _).run (height g) x) z 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have ht (i : Fin m) : Meets ((.flag true : Code (Request d m) _).run (height g) x)
      (Support.all m i) 1 0 := ⟨rfl,le_rfl,le_rfl⟩
  have h₀ (_i : Fin m) : Meets ((.lit false : Code (Request d m) _).run (height g) x)
      0 1 2 := ⟨rfl,le_rfl,height_zero g⟩
  have hw := Code.pair_meets (Code.seq_meets hp (format_ok hB).1)
    (Code.pair_meets (Code.tab_meets ht) (Code.pair_meets hq (Code.tab_meets h₀)))
  rw [Fintype.card_fin] at hw
  exact hw.weaken (by omega) (by omega)

theorem launch_ok (hq : Stage.Achieves q (2*m) 0 w P) (hf : Inspects f v G)
    (hB : B.Small g b) (hz : Stage.Alphabet g (b+5) z) (Q : ℕ[X]) :
    ∃ y, Meets ((launch q f).run (height g) (z,B.buf)) y
      (firstW m w v) (firstH P m d G b) ∧
      Current B z g (b+5) (2+increment P (b+5) d m) Q [] y := by
  let a := instanceOf B
  let s := Support.all m
  let x : Input d m K := (a,s,z,fun _ => 0)
  obtain ⟨t',hw,ht,hn⟩ := execute_ok hq hf (format_ok hB).2 hz
    (fun _ => height_zero g) (zero_close a s)
  let r := Pencil.rank a s
  let y : Round d m K := (a,r,s,z,t')
  have he : Meets ((.pair (.seq .fst .fst) (.pair (.seq .snd .fst)
      (.pair (.seq .fst (.seq .snd .fst)) (.seq .snd .snd))) :
      Code (Both (Input d m) (Both Index (Carry d m))) _).run (height g) (x,r,z,t')) y
      0 0 := ⟨rfl,le_rfl,le_rfl⟩
  refine ⟨y,(Code.seq_meets (start_ok hB z) (Code.keep_meets hw he)).weaken
    (by unfold firstW; omega) (by unfold firstH; omega),rfl,rfl,rfl,rfl,?_,hn,?_⟩
  · simpa using ht
  · rfl

theorem answer_ok (hq : Stage.Achieves q (2*m) 0 w P) (hu : Stage.Achieves u 2 0 w' Q)
    (hh : Envelopes Q H) (hf : Inspects f v G)
    (hB : B.Small g b) (hz : Stage.Alphabet g (b+5) z) (full : Bool) :
    ∃ y, Meets ((answer full q u f).run (height g) (z,B.buf)) y
      (answerW full m w w' v) (answerH P Q H m d G b) ∧ Keeps full B y := by
  have hl : [].length (α := Fin m) + (todo full m).length ≤ m := by
    cases full <;> simp [todo]
  obtain ⟨x,hx,hc⟩ := launch_ok hq hf hB hz Q
  obtain ⟨y,hy,hc'⟩ := deletions hu hf hh (format_ok hB).2 hz (todo full m) hl hc
  have he : Meets ((.pair (.seq .snd .fst) (.seq .snd (.seq .snd .fst)) :
      Code (Round d m) (Reply m)).run (height g) y) (y.2.1,y.2.2.1) 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  obtain ⟨_,hr,_,_,_,_,hp⟩ := hc'
  refine ⟨_,(Code.seq_meets hx (Code.seq_meets hy he)).weaken
    (by unfold answerW; omega) (by unfold answerH; omega),hr,fun h => ?_⟩
  subst full
  simp only [todo,ite_true,List.append_nil,List.reverse_reverse,hr] at hp
  rw [hp]
  exact first_fold _

end Rank2.Assembly

