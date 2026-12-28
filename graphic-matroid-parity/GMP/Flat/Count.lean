import GMP.Flat.Loop

/-! # Histogram and prefix counts for one stable pass -/

namespace GMP.Flat

open GMP.Cost GMP.Reduction.ArrayCode GMP.Execution.ScalarTrace

section

variable {E F : Type} [Field F] [DecidableEq F] {d : E → Digit} {src : E → Array ℕ}
    {n : E → ℕ}

/-- A digit applied to an input label and a fixed read-only context. -/
def DigitCode (F : Type) [Field F] [DecidableEq F] (d : E → Digit) :=
  Formula F (fun z : E × ℕ => d z.1 z.2)

def DigitCode.focus {X : Type} (h : DigitCode F d) {g : X → E} (v : Borrow F g) :
    DigitCode F (fun x => d (g x)) :=
  Formula.input (.pair (.comp (.fst .arg) v) (.snd .arg)) h

def planBump (hd : DigitCode F d) (hs : Borrow F src) :
    Plan F (fun z : ℕ × E × Array ℕ =>
      keep z.2.1 (bump (d z.2.1) (src z.2.1) z.1 z.2.2)) := by
  unfold bump
  apply saveBind
  · exact .read .index (.comp (.fst (.snd .arg)) hs) (.fst .arg) (.lit .index 0)
  apply saveBind
  · exact .input (.pair (.fst (.snd (.fst .arg))) (.snd .arg)) hd
  apply saveBind
  · exact .read .index (.snd (.snd (.fst (.fst .arg)))) (.snd .arg) (.lit .index 0)
  apply saveBind
  · exact .idx .add (.snd .arg) (.lit .index 1)
  apply saveEdit
  · exact .comp .fst (.comp .fst (.comp .fst (.comp .fst .snd)))
  · exact .snd (.fst (.fst .arg))
  · exact .snd .arg

private def buildTable {body : E → ℕ → Array ℕ → Run (Array ℕ)}
    (hs : Borrow F src) (hn : Borrow F n)
    (h : Plan F (fun z : ℕ × (E × ℕ) × Array ℕ =>
      keep z.2.1 (body z.2.1.1 z.1 z.2.2))) :
    Plan F (fun x => keep x (Cost.bind (alloc (n x) 0) fun t =>
      Cost.bind (size (src x)) fun m => loop m (body x) t)) := by
  have step := planDynamic (body := body) h
  have sizeStep := saveBind (p := fun z : E × Array ℕ => size (src z.1))
    (e := fun z => z.1) (q := fun z m => loop m (body z.1) z.2)
    (Formula.size (.comp (.fst .arg) hs)) step
  exact saveJoin (p := fun x => alloc (n x) 0)
    (q := fun x t => Cost.bind (size (src x)) fun m => loop m (body x) t)
    (.extend .index hn (.lit .index 0)) sizeStep

private theorem histogram_def (digit : Digit) (a : Array ℕ) (n : ℕ) :
    histogram digit a n = Cost.bind (alloc n 0) fun t =>
      Cost.bind (size a) fun m => loop m (bump digit a) t := rfl

private def tabulateRecipe
    (f : Digit → Array ℕ → ℕ → Array ℕ → Run (Array ℕ))
    (checked : ∀ {E' : Type} {d' : E' → Digit} {src' : E' → Array ℕ},
      DigitCode F d' → Borrow F src' →
      Plan F (fun z : ℕ × E' × Array ℕ =>
        keep z.2.1 (f (d' z.2.1) (src' z.2.1) z.1 z.2.2)))
    (hd : DigitCode F d) (hs : Borrow F src) (hn : Borrow F n) :
    Plan F (fun x => keep x (Cost.bind (alloc (n x) 0) fun t =>
      Cost.bind (size (src x)) fun m => loop m (f (d x) (src x)) t)) := by
  have hd' : DigitCode F (fun p : E × ℕ => d p.1) := hd.focus (.fst .arg)
  have hs' : Borrow F (fun p : E × ℕ => src p.1) := .comp (.fst .arg) hs
  exact buildTable (body := fun e => f (d e) (src e)) hs hn (checked hd' hs')

def planHistogram (hd : DigitCode F d) (hs : Borrow F src) (hn : Borrow F n) :
    Plan F (fun x => keep x (histogram (d x) (src x) (n x))) := by
  simp only [histogram_def]
  exact tabulateRecipe bump (fun {_ _ _} => planBump) hd hs hn

def planPrefixStep :
    Plan F (fun z : ℕ × Array ℕ × ℕ => prefixStep z.1 z.2) := by
  unfold prefixStep
  apply bindPlan
  · exact .read .index (.fst (.snd .arg)) (.fst .arg) (.lit .index 0)
  apply bindPlan
  · exact .idx .add (.snd (.snd (.fst .arg))) (.snd .arg)
  exact .pipe (.update .index
    (.comp (.split (.comp .fst (.comp .snd .fst)) .arg) .swap)
    (.fst (.fst (.fst .arg))) (.snd (.snd (.fst (.fst .arg)))))
    (.value .swap)

def planPrefix (hn : Borrow F n) :
    Plan F (fun z : E × Array ℕ => keep z.1 (prefixScan (n z.1) z.2)) := by
  have sweep := planLoop (body := fun i (_ : E) => prefixStep i) hn
    (.input rotateFirst (.frame planPrefixStep))
  exact .input (.split .arg (.save .index (.lit .index 0)))
    (.pipe sweep (.value (.split .arg .fst)))

end

end GMP.Flat
