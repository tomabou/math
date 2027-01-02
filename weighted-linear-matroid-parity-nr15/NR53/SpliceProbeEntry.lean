import NR53.SpliceLogVirtual
import NR53.TraceGridProbe

/-! A contact computation only observes one chronological entry. Restrict the virtual book to one axis and keep the matrix view. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve.Splice
open Front Panel Scope OrderTree
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m i j k : ℕ}
variable {x : I → X} {B : I → Data F} {N K J ℓ : I → ℕ}
  {V : I → Plate F} {D : I → Ids} {Q : I → Index} {Y : I → Stick F}

abbrev Strip (F : Type) := (ℕ × OrderTree.Log.Book) × ℕ × Mem (ℕ × F)

def history (a : Data F) (s : Strip F) :=
  Look.spliceLog a s.1.1 s.1.2 s.2.1 s.2.2

def whenOn (s : Strip F) (i : ℕ) := OrderTree.Log.whenAt s.1.1 s.1.2 s.2.1 i
def backOn (s : Strip F) (t : ℕ) := OrderTree.Log.reverseAt s.1.1 s.1.2 s.2.1 t

def singlePane (a : Data F) (s : Strip F) (j : ℕ) : Pane F :=
  let t := whenOn s (j-1)
  (a,(fun _ => (decide (0 < t),s.2.2 (j-1))),fun _ => t)

def lengthFee (s : Strip F) (ℓ : ℕ) := access s.1.1 + (ℓ+1)

theorem length_parts (s : Strip F) (ℓ : ℕ) :
    (access s.1.1:ℝ) ≤ lengthFee s ℓ ∧ (ℓ:ℝ)+1 ≤ lengthFee s ℓ := by
  simp [lengthFee]
  positivity

/-! Read the forward and inverse time maps and form a constant-default pane for a single contact. -/
section
variable {S : I → Strip F}

theorem paid_when (s : Paid F x S T) (a : Paid F x J T)
    (e : ∀ i, (access (S i).1.1:ℝ) ≤ T i) :
    Paid F x (fun i => whenOn (S i) (J i)) T := by
  have z := Fixed.var (F:=F) (X:=Strip F × ℕ)
  exact (s.pair a).seq ((OrderTree.Log.paid_whenAt z.fst.fst.fst z.fst.fst.snd
    z.fst.snd.fst z.snd _).mono e)

theorem paid_back (s : Paid F x S T) (a : Paid F x J T)
    (e : ∀ i, (access (S i).1.1:ℝ) ≤ T i) :
    Paid F x (fun i => backOn (S i) (J i)) T := by
  have z := Fixed.var (F:=F) (X:=Strip F × ℕ)
  exact (s.pair a).seq ((OrderTree.Log.paid_reverseAt z.fst.fst.fst z.fst.fst.snd
    z.fst.snd.fst z.snd _).mono e)

theorem paid_single (b : Paid F x (fun i => dropGrid (B i)) T) (s : Paid F x S T)
    (j : Paid F x J T) (l : Budget T) (e : ∀ i, (access (S i).1.1:ℝ) ≤ T i) :
    Paid F x (fun i => cutPane (singlePane (B i) (S i) (J i))) T := by
  have a := j.thenFixed (Fixed.var.dec (.num 1)) l
  have w := paid_when s a e
  have c := (s.snd.snd.pair a).thenFixed (Fixed.left.get Fixed.right) l
  have v := Fixed.var (F:=F) (X:=ℕ × ℕ × F)
  exact b.pair ((w.pair c).thenFixed
    ((((Fixed.num 0).lt v.fst).pair v.snd).empty.pair v.fst.empty) l)

end

end NR53.Reserve.Splice
