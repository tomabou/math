import GMP.Reduction.Array.Pass
import GMP.Reduction.Array.CheckCounts
import GMP.Reduction.Array.Double

/-! # A uniform counting pass with scalar read/write ownership checked -/

namespace GMP.Reduction.ArrayCode

open GMP.Cost

variable {E F : Type} [Field F] [DecidableEq F] {d : E → Digit} {src : E → Array ℕ}
    {n : E → ℕ}

theorem checkedPlace (hd : ReadDigit F d) (hs : View F src) :
    Checked F (fun z : ℕ × E × Cells =>
      keep z.2.1 (place (d z.2.1) (src z.2.1) z.1 z.2.2)) := by
  unfold place
  apply letKeep
  · exact .read .index (.comp (.fst (.snd .arg)) hs) (.fst .arg) (.lit .index 0)
  apply letKeep
  · exact .input (.pair (.fst (.snd (.fst .arg))) (.snd .arg)) hd
  apply letKeep
  · exact .read .index (.fst (.snd (.snd (.fst (.fst .arg))))) (.snd .arg) (.lit .index 0)
  apply letKeep
  · exact .idx .add (.snd .arg) (.lit .index 1)
  apply dualWrite
  · exact .comp .fst (.comp .fst (.comp .fst (.comp .fst .snd)))
  · exact .snd (.fst (.fst .arg))
  · exact .snd .arg
  · exact .snd (.fst .arg)
  · exact .snd (.fst (.fst (.fst .arg)))

private theorem scatterRecipe
    (f : Digit → Array ℕ → ℕ → Cells → Run Cells)
    (checked : ∀ {E' : Type} {d' : E' → Digit} {src' : E' → Array ℕ},
      ReadDigit F d' → View F src' →
      Checked F (fun z : ℕ × E' × Cells =>
        keep z.2.1 (f (d' z.2.1) (src' z.2.1) z.1 z.2.2)))
    (hd : ReadDigit F d) (hs : View F src) :
    Checked F (fun z : E × Array ℕ => keep z.1
      (Cost.bind (size (src z.1)) fun m =>
       Cost.bind (alloc m 0) fun out =>
       Cost.bind (loop m (f (d z.1) (src z.1)) (z.2,out)) fun result =>
       ret result.2)) := by
  have hd' : ReadDigit F (fun p : E × ℕ => d p.1) := hd.focus (.fst .arg)
  have hs' : View F (fun p : E × ℕ => src p.1) := .comp (.fst .arg) hs
  have step := checkedDynamic (body := fun e => f (d e) (src e)) (checked hd' hs')
  have finish := Checked.pipe step (.value (.split .arg .snd))
  have rearrange : Move F (fun z : ((E × Array ℕ) × ℕ) × Array ℕ =>
      ((z.1.1.1,z.1.1.2,z.2),z.1.2)) :=
    .comp swapLast (.split .assoc .arg)
  have allocStep := Checked.pipe
    (Checked.extend (n := fun z : (E × Array ℕ) × ℕ => z.2) .index (.snd .arg) (.lit .index 0))
    (Checked.input rearrange finish)
  exact letKeep (e := fun z => z.1) (p := fun z : E × Array ℕ => size (src z.1))
    (q := fun z m => Cost.bind (alloc m 0) fun out =>
       Cost.bind (loop m (f (d z.1) (src z.1)) (z.2,out)) fun result => ret result.2)
    (Expr.size (.comp (.fst .arg) hs)) allocStep

private theorem scatter_def (d : Digit) (src dst : Array ℕ) :
    scatter d src dst = Cost.bind (size src) fun m =>
      Cost.bind (alloc m 0) fun out =>
      Cost.bind (loop m (place d src) (dst,out)) fun result => ret result.2 := rfl

theorem checkedScatter (hd : ReadDigit F d) (hs : View F src) :
    Checked F (fun z : E × Array ℕ => keep z.1 (scatter (d z.1) (src z.1) z.2)) := by
  simp only [scatter_def]
  exact scatterRecipe place (fun {_ _ _} => checkedPlace) hd hs

theorem checkedPass (hd : ReadDigit F d) (hs : View F src) (hn : View F n) :
    Checked F (fun x => keep x (pass (d x) (src x) (n x))) := by
  exact joinKeep (p := fun x => histogram (d x) (src x) (n x))
    (q := fun x t => Cost.bind (prefixScan (n x) t) (scatter (d x) (src x)))
    (checkedHistogram hd hs hn) (Checked.pipe (checkedPrefix hn) (checkedScatter hd hs))

end GMP.Reduction.ArrayCode
