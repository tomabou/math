import FastLDMI.MM.Pipeline
import FastLDMI.MM.Prepare

/-!
Pivot using a compact principal block. All elimination is confined to
the selected submatrix. The remaining products have the exact inner
dimension specified by the compacted mask.
-/

namespace FastLDMI.MM.Schur
open Expr Matrix

abbrev State (F : Type) (m k : ℕ) := Sq F m × Parts F m k × Report F k k

variable {F : Type} [Field F] [DecidableEq F] {m k : ℕ} {s : Seed} {d : Bank}

def extend : Pipeline F (Sq F m × Parts F m k) (State F m k) :=
  .pair (.basic fst) (.pair (.basic snd) (.pipe (.basic snd.left) .solve))

def finish (hk : k ≤ m) : Pipeline F (State F m k) (Bool × Sq F m) :=
  let ok : Pipeline F (State F m k) Bool :=
    .basic (snd.right.right.left.right.pipe allBits)
  let G : Pipeline F (State F m k) (Sq F k) := .basic snd.right.left
  let X : Pipeline F (State F m k) (Rect F m k) := .basic snd.left.right.left
  let Y : Pipeline F (State F m k) (Rect F k m) := .basic snd.left.right.right
  let tmp := (G.pair Y).pipe (.product hk le_rfl hk)
  let delta := (X.pair tmp).pipe (.product le_rfl le_rfl hk)
  ok.pair ((Pipeline.pair (.basic fst) delta).pipe (.basic plus))

def selected (hk : k ≤ m) : Pipeline F (Indexed F m k) (Bool × Sq F m) :=
  ((Pipeline.pair (.basic fst) (.basic prepare)).pipe extend).pipe (finish hk)

theorem selected_val (s : Seed) (hk : k ≤ m) (A : Sq F m) (f : Fin k → Fin m) :
    let z := (eliminate s (core A f)).value
    (selected hk).val s (A,f) =
      ((allBits (F := F)).val z.2.1.2,correction A f z.1) := by
  simp only [selected,Pipeline.val,prepare_val]
  rfl

theorem full_iff {A : Sq F k} {z : Report F k k} (g : ValidReport A z) :
    (allBits (F := F)).val z.2.1.2 = true ↔ z.1 * A = 1 := by
  rw [all_val,g.colFlags]
  have u := g.inv.cols.all_iff
  rw [← Matrix.transpose_mul,← Matrix.transpose_one (n := Fin k) (α := F), Matrix.transpose_inj] at u
  exact u

theorem selected_valid (hs : Good s) {b : Flags m} {f : Fin k → Fin m} (h : Chosen b f)
    (A : Sq F m) : PivotResult A b ((selected h.le).val s (A,f)) := by
  rw [selected_val]
  let z := (eliminate s (core A f)).value
  have v : ValidReport (core A f) z := eliminate_valid hs _
  let ok := (allBits (F := F)).val z.2.1.2
  have reg : ok = true ↔ LDMI.Reg A (mask b) := (full_iff v).trans (h.core_iff v.inv)
  have sw : ok = true → LDMI.Pivot A (mask b) (correction A f z.1) :=
    fun htest => h.pivot ((full_iff v).mp htest)
  have alt : LDMI.Alt A → ok = true → LDMI.Alt (correction A f z.1) :=
    fun a htest => pivot_alt a (reg.mp htest) (sw htest)
  exact ⟨reg,sw,alt,fun a htest => principal_inverse a (alt a htest) (sw htest)⟩

/-- Bind the compaction once, load the length and index-array reference,
write the pair of input references, then run the pipeline. -/
def compressed (s : Seed) (d : Bank) (b : Flags m) (A : Sq F m) : Result (Bool × Sq F m) :=
  let u := compact b
  let z := (selected (compact_chosen b).le).run s d (A,u.value.index)
  ⟨z.value,u.cost+1+2+2+1+z.cost⟩

theorem compressed_valid (hs : Good s) (hd : d.Good) (b : Flags m) (A : Sq F m) :
    PivotResult A b (compressed s d b A).value := by
  rw [compressed]
  simp only [Pipeline.run_eq hs hd]
  exact selected_valid hs (compact_chosen b) A

def compressedTask (s : Seed) (d : Bank) : Scaling.Task (Sq F m × Flags m) (Bool × Sq F m) :=
  fun x z t => compressed s d x.2 x.1 = ⟨z,t⟩

theorem compressed_deterministic (s : Seed) (d : Bank) :
    Scaling.Task.Deterministic (compressedTask (F := F) (m := m) s d) :=
  fun u v => Result.mk.inj (u.symm.trans v)

end FastLDMI.MM.Schur
