import Rank2.UniformExtension.Degree
import Rank2.UniformExtension.Detect
import Rank2.UniformExtension.GateBounds

/-! Emit all table reads to populate the extension constants from the
residues already produced by the characteristic scan. -/
set_option autoImplicit false
namespace Rank2.UniformExtension
open UniformMM UniformMM.Emission
variable {d n p : ℕ} {K : Type} [Field K] [DecidableEq K]

abbrev Input (d : ℕ) := Shape.arr d .num
abbrev Symbols (d n : ℕ) := Shape.arr d (Block n)
abbrev Cells (d n : ℕ) (K : Type) := Vector (Array2 K n n) d

def insert (T : Fin d → Sq n ℕ) (ht : ∀ a i j, T a i j < d) :
    Emit (Input d) (Symbols d n) :=
  Emission.tab fun a => Emission.matrix fun i j =>
    (arg.fetch ⟨T a i j,ht a i j⟩).charge 5

theorem insert_code (T : Fin d → Sq n ℕ) (ht : ∀ a i j, T a i j < d) :
    (insert T ht).code = Extension.putSymbols T ht := by
  simp only [insert,code_tab,code_matrix,code_charge,code_fetch,code_arg,Extension.putSymbols]

def insertTime (d n : ℕ) := d * (n * (n * 13 + 8) + 8) + 3

theorem insert_work (T : Fin d → Sq n ℕ) (ht : ∀ a i j, T a i j < d) :
    (insert T ht).work ≤ insertTime d n :=
  tab_work (fun _ => matrix_work (fun _ _ => (le_rfl : 8 ≤ 8)))

def populate (T : Fin d → Sq n ℕ) (ht : ∀ a i j, T a i j < d)
    (z : Vector K d) : Meter (Cells d n K) :=
  let t := insert T ht
  let r := t.tape.exec (fun _ => 0) z
  ⟨r.val,8*t.work+r.work⟩

def populateTime (d n : ℕ) := 8*insertTime d n+d*(Extension.cellW n+2)

theorem populate_ok (T : Fin d → Sq n ℕ) (ht : ∀ a i j, T a i j < d) :
    let r := populate T ht (detect K d).val.saved
    (∀ a, graph (r.val.get a) = Extension.rebase (T a) K) ∧ r.work ≤ populateTime d n := by
  have he : Shape.view (Input d) (detect K d).val.saved = Extension.residues d K :=
    funext saved_val
  have h := Tape.agrees (fun _ => 0) (insert T ht).tape (detect K d).val.saved
  have ht' := Extension.symbols_eval (K:=K) T ht
  rw [Fintype.card_fin] at ht'
  dsimp only [Tape.standard,Yield.shape] at h
  rw [he] at h
  rw [← Emission.code,insert_code] at h
  obtain ⟨hv,hw,_⟩ := h
  exact ⟨fun a => congrFun (hv.trans ht'.1) a,
    Nat.add_le_add (Nat.mul_le_mul_left _ (insert_work T ht)) (hw.le.trans ht'.2)⟩

/-- Generate an actual dimension for the calling loops. This bill
also permits callers to recompute it instead of sharing a cached word. -/
abbrev widthRun (d : ℕ) : Meter ℕ :=
  let s := stages d
  ⟨degree s.val,s.work+8*(s.val+1)+8⟩

theorem widthRun_val (d : ℕ) : (widthRun d).val = width d := rfl

theorem widthRun_work (d : ℕ) : (widthRun d).work ≤ 64*(d+1) := by
  have h₁ := degree_ge (stages d).val
  have h₂ := (stages_ok d).2
  have h₃ := Extension.logarithm_bound d
  have h₄ := stages_work d
  unfold widthRun
  dsimp only
  omega

theorem small_entries [Fact p.Prime] (hp : p ≤ d) :
    ∀ a i j, (built p d).val a i j < d :=
  fun a i j => ((built_symbols (p:=p) d).1 a i j).trans_le hp

end Rank2.UniformExtension
