import GMP.Shell.Collect

/-! # Structural pseudocode certificate for two-pass compaction -/

namespace GMP.Shell

open GMP.Cost GMP.Reduction.ArrayCode

variable {A E F : Type} [Field F] [DecidableEq F]
variable {f : E → Flag} {g : E → Generator A} {n : E → ℕ} {d : E → A}

theorem checkedCount (hf : ReadFlag F f) :
    Checked F (fun z : ℕ × E × ℕ =>
      keep z.2.1 (countCell (f z.2.1) z.1 z.2.2)) := by
  unfold countCell
  apply branchKeep
  · exact .input (.pair (.fst (.snd .arg)) (.fst .arg)) hf
  · apply letKeep
    · exact .idx .add (.snd (.snd .arg)) (.lit .index 1)
    exact .value (.split (.comp .snd .fst) .arg)
  exact .value .snd

theorem checkedEmit (hf : ReadFlag F f) (hg : Reads F g) :
    Checked F (fun z : ℕ × E × ℕ × Array A =>
      keep z.2.1 (emitCell (f z.2.1) (g z.2.1) z.1 z.2.2)) := by
  unfold Reads at hg
  unfold emitCell
  apply branchKeep
  · exact .input (.pair (.fst (.snd .arg)) (.fst .arg)) hf
  · apply letKeep
    · exact .input (.pair (.fst (.snd .arg)) (.fst .arg)) hg
    apply letKeep
    · exact .idx .add (.fst (.snd (.snd (.fst .arg)))) (.lit .index 1)
    have m : Move F (fun z : ((ℕ × E × ℕ × Array A) × A) × ℕ =>
        ((z.1.1.2.1,z.2),z.1.1.2.2.2)) := by certify_cost
    have edit := Checked.update hg.scalar m
      (.fst (.snd (.snd (.fst (.fst .arg))))) (.snd (.fst .arg))
    exact Checked.pipe edit (.value .assoc)
  exact .value .snd

theorem checkedCollect (hn : View F n) (hd : View F d) (hf : ReadFlag F f) (hg : Reads F g) :
    Checked F (fun z => keep z (collect (d z) (n z) (f z) (g z))) := by
  have count := checkedLoop (body := fun i z => countCell (f z) i) hn (checkedCount hf)
  have first := Checked.input (.save .index (.lit .index 0)) count
  have step := checkedEmit hf hg
  unfold Reads at hg
  have space := Checked.extend (n := fun z : E × ℕ => z.2)
    hg.scalar (.snd .arg) (.comp (.fst .arg) hd)
  have m : Move F (fun z : (E × ℕ) × Array A => (z.1.1,0,z.2)) := by certify_cost
  have second := checkedLoop (body := fun i z => emitCell (f z) (g z) i) hn step
  exact Checked.pipe first (Checked.pipe space (Checked.input m
    (Checked.pipe second (.value (.split .arg .snd)))))

end GMP.Shell
