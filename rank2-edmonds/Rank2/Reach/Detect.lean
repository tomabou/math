import Rank2.Reach.Sample

/-! Test all pairs of a row of the current projector and a column of
the terminal panel. The first nonzero transfer gives a new column. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Reach
open Matrix Transfer Pencil Run Polynomial

variable {m d w : ℕ} {K I J : Type} [Field K]
variable {F : Type} [Field F] {A : Matrix (Line m) (Line m) K} {B : Matrix (Line m) (Line m) K}
  {D : Matrix (Line m) J K} {x y : Fin m → K}
local notation "T" => Line m
open Internal
open Code Elim
variable {G b h n p t r v : ℕ} [DecidableEq K] {g : Gauge K}
  {z : Fin d → K} {P Q : ℕ[X]}
variable {kit : Tools d m} [Fintype J]

abbrev Question (d m : ℕ) (J : Type) :=
  Both (Point d) (Both (LMat m) (Both (LMat m) (Mat (Line m) J)))
abbrev Place (m : ℕ) (J : Type) := Line m × J

def examine (d : ℕ) (i : Place m J) : Code (Question d m J) (Ask d m) :=
  .pair .fst (.pair (.matrix fun _ k => .get (.seq .snd .fst) i.1 k)
    (.pair (.seq (.seq .snd .snd) .fst)
      (.matrix fun k _ => .get (.seq (.seq .snd .snd) .snd) k i.2)))

theorem examine_ok (hw : Big m w) (hz : Stage.Bounded g h z) (ha : Small g h A)
    (hb : Small g h B) (hd : Small g h D) (i : Place m J) :
    Cost g (examine d i) (z,A,B,D) (z,getL A i.1,B,getR D i.2) (2*w) h := by
  have h₀ : Cost g (.fst : Code (Question d m J) _) (z,A,B,D) z 0 h :=
    ⟨⟨rfl,le_rfl,Nat.zero_le _⟩,hz⟩
  have h₁ : Cost g (.seq .snd .fst : Code (Question d m J) _) (z,A,B,D) A 0 h :=
    ⟨⟨rfl,le_rfl,Nat.zero_le _⟩,ha⟩
  have h₂ : Cost g (.seq (.seq .snd .snd) .fst : Code (Question d m J) _) (z,A,B,D) B 0 h :=
    ⟨⟨rfl,le_rfl,Nat.zero_le _⟩,hb⟩
  have h₃ : Cost g (.seq (.seq .snd .snd) .snd : Code (Question d m J) _) (z,A,B,D) D 0 h :=
    ⟨⟨rfl,le_rfl,Nat.zero_le _⟩,hd⟩
  have hl := (Cost.matrix (M:=getL A i.1) fun _ k => h₁.cell i.1 k).weaken
    (area hw (size_unit m) (size_line m) (by decide)) le_rfl
  have hr := (Cost.matrix (M:=getR D i.2) fun k _ => h₃.cell k i.2).weaken
    (area hw (size_line m) (size_unit m) (by decide)) le_rfl
  exact (h₀.pair (hl.pair (h₂.pair hr))).weaken (by omega) (by omega)


def trial (kit : Tools d m) (i : Place m J) : Code (Question d m J) (Sample m) :=
  (examine d i).seq (candidate kit)

def nonzero {W : Wire} (p : Code W Scalar) : Code W Flag :=
  .cond (.isZero p) (.flag false) (.flag true)

theorem nonzero_ok {W : Wire} {a : W K} {p : Code W Scalar} {u : K} (hp : Cost g p a u w h) :
    Cost g (nonzero p) a (decide (u≠0)) (w+3) h := by
  have hv : Cost g (if decide (u=0) then .flag false else .flag true : Code W Flag)
      a (decide (u≠0)) 1 0 := by
    by_cases hu : u=0
    · simpa [hu] using Cost.flag g a false
    · simpa [hu] using Cost.flag g a true
  exact (Cost.cond hp.test hv).weaken (by omega) (by omega)

def test (kit : Tools d m) (i : Place m J) : Code (Question d m J) Flag :=
  nonzero (.get (times (.seq .snd .fst) (.seq (trial kit i) .snd)) i.1 ())

def testH (P Q : ℕ[X]) (d m G h : ℕ) := dotH m h (candidateH P Q d m G h)+2

theorem probe (hk : Fits kit w G P Q) (hz : Stage.Alphabet g h z)
    (ha : Small g h A) (hb : Small g h B) (hd : Small g h D) (i : Place m J) :
    ∃ y, (∀ j, y j ∈ Set.range z) ∧ regular B (scales y) ∧
      Stage.Close (pack (getL A i.1) B (getR D i.2)) (Support.all m) y 0 ∧
      Cost g (trial kit i) (z,A,B,D) (y,res B (scales y)*getR D i.2)
        (46*w) (testH P Q d m G h) ∧
      Cost g (test kit i) (z,A,B,D) (decide ((A*(res B (scales y)*getR D i.2)) i.1 () ≠ 0))
        (46*w) (testH P Q d m G h) := by
  have he := examine_ok hk.size hz.2 ha hb hd i
  obtain ⟨y,hy,hr,hs,hc⟩ := hk.candidate hz
    (A:=getL A i.1) (B:=B) (D:=getR D i.2) he.low.2
  have ht := (he.seq hy).weaken (le_refl _) (show max h (candidateH P Q d m G h) ≤
      candidateH P Q d m G h by unfold candidateH; omega)
  have ha' : Cost g (.seq .snd .fst : Code (Question d m J) _) (z,A,B,D) A 0 h :=
    ⟨⟨rfl,le_rfl,Nat.zero_le _⟩,ha⟩
  have hf := nonzero_ok ((times_ok hk.size (size_line m) (size_line m) (size_unit m) ha' ht.right).cell i.1 ())
  exact ⟨y,hr,hs,hc,ht.weaken (by omega) (by unfold testH dotH; omega),
    hf.weaken (by have := large hk.size; omega) (by unfold testH; omega)⟩

end Rank2.Reach
