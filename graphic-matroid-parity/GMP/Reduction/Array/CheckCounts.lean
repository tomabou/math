import GMP.Reduction.Array.Check
import GMP.Reduction.Array.Counts

/-! # Syntax certification of the two counting loops -/

namespace GMP.Reduction.ArrayCode

open GMP.Cost

variable {E F : Type} [Field F] [DecidableEq F] {d : E → Digit} {src : E → Array ℕ}
    {n : E → ℕ}

/-- A digit applied to an input label and a fixed read-only context. -/
def ReadDigit (F : Type) [Field F] [DecidableEq F] (d : E → Digit) :=
  Expr F (fun z : E × ℕ => d z.1 z.2)

theorem ReadDigit.focus {X : Type} (h : ReadDigit F d) {g : X → E} (v : View F g) :
    ReadDigit F (fun x => d (g x)) :=
  Expr.input (.pair (.comp (.fst .arg) v) (.snd .arg)) h

theorem checkedBump (hd : ReadDigit F d) (hs : View F src) :
    Checked F (fun z : ℕ × E × Array ℕ =>
      keep z.2.1 (bump (d z.2.1) (src z.2.1) z.1 z.2.2)) := by
  unfold bump
  apply letKeep
  · exact .read .index (.comp (.fst (.snd .arg)) hs) (.fst .arg) (.lit .index 0)
  apply letKeep
  · exact .input (.pair (.fst (.snd (.fst .arg))) (.snd .arg)) hd
  apply letKeep
  · exact .read .index (.snd (.snd (.fst (.fst .arg)))) (.snd .arg) (.lit .index 0)
  apply letKeep
  · exact .idx .add (.snd .arg) (.lit .index 1)
  apply editKeep
  · exact .comp .fst (.comp .fst (.comp .fst (.comp .fst .snd)))
  · exact .snd (.fst (.fst .arg))
  · exact .snd .arg

private theorem buildTable {body : E → ℕ → Array ℕ → Run (Array ℕ)}
    (hs : View F src) (hn : View F n)
    (h : Checked F (fun z : ℕ × (E × ℕ) × Array ℕ =>
      keep z.2.1 (body z.2.1.1 z.1 z.2.2))) :
    Checked F (fun x => keep x (Cost.bind (alloc (n x) 0) fun t =>
      Cost.bind (size (src x)) fun m => loop m (body x) t)) := by
  have step := checkedDynamic (body := body) h
  have sizeStep := letKeep (p := fun z : E × Array ℕ => size (src z.1))
    (e := fun z => z.1) (q := fun z m => loop m (body z.1) z.2)
    (Expr.size (.comp (.fst .arg) hs)) step
  exact joinKeep (p := fun x => alloc (n x) 0)
    (q := fun x t => Cost.bind (size (src x)) fun m => loop m (body x) t)
    (.extend .index hn (.lit .index 0)) sizeStep

private theorem histogram_def (digit : Digit) (a : Array ℕ) (n : ℕ) :
    histogram digit a n = Cost.bind (alloc n 0) fun t =>
      Cost.bind (size a) fun m => loop m (bump digit a) t := rfl

private theorem tabulateRecipe
    (f : Digit → Array ℕ → ℕ → Array ℕ → Run (Array ℕ))
    (checked : ∀ {E' : Type} {d' : E' → Digit} {src' : E' → Array ℕ},
      ReadDigit F d' → View F src' →
      Checked F (fun z : ℕ × E' × Array ℕ =>
        keep z.2.1 (f (d' z.2.1) (src' z.2.1) z.1 z.2.2)))
    (hd : ReadDigit F d) (hs : View F src) (hn : View F n) :
    Checked F (fun x => keep x (Cost.bind (alloc (n x) 0) fun t =>
      Cost.bind (size (src x)) fun m => loop m (f (d x) (src x)) t)) := by
  have hd' : ReadDigit F (fun p : E × ℕ => d p.1) := hd.focus (.fst .arg)
  have hs' : View F (fun p : E × ℕ => src p.1) := .comp (.fst .arg) hs
  exact buildTable (body := fun e => f (d e) (src e)) hs hn (checked hd' hs')

theorem checkedHistogram (hd : ReadDigit F d) (hs : View F src) (hn : View F n) :
    Checked F (fun x => keep x (histogram (d x) (src x) (n x))) := by
  simp only [histogram_def]
  exact tabulateRecipe bump (fun {_ _ _} => checkedBump) hd hs hn

theorem checkedPrefixStep :
    Checked F (fun z : ℕ × Array ℕ × ℕ => prefixStep z.1 z.2) := by
  unfold prefixStep
  apply letChecked
  · exact .read .index (.fst (.snd .arg)) (.fst .arg) (.lit .index 0)
  apply letChecked
  · exact .idx .add (.snd (.snd (.fst .arg))) (.snd .arg)
  exact .pipe (.update .index
    (.comp (.split (.comp .fst (.comp .snd .fst)) .arg) .swap)
    (.fst (.fst (.fst .arg))) (.snd (.snd (.fst (.fst .arg)))))
    (.value .swap)

theorem checkedPrefix (hn : View F n) :
    Checked F (fun z : E × Array ℕ => keep z.1 (prefixScan (n z.1) z.2)) := by
  have sweep := checkedLoop (body := fun i (_ : E) => prefixStep i) hn
    (.input swapFirst (.frame checkedPrefixStep))
  exact .input (.split .arg (.save .index (.lit .index 0)))
    (.pipe sweep (.value (.split .arg .fst)))

end GMP.Reduction.ArrayCode
