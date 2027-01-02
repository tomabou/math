import NR15.WP.Fill
import NR15.WP.Pay
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.WP
open NR53 NR15.Run NR15.DP Finset
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X Y Z : Type}
  {R V S P Q D E H U : Finset ℕ} {A : Columns F}
  {a b c d v w : Col F} {i j k l m n : ℕ} {x y t : F}
  {h u : ℕ} {s r : ℕ → ℕ} {γ χ : ℕ → Bool} {β η : Bool}


abbrev Span := ℕ × Mem ℕ
abbrev Rows := Span × Span

def side (w : Rows) (c : Bool) := if c then w.1 else w.2
def Seen (R : Finset ℕ) (γ : ℕ → Bool) (w : Rows) :=
  ∀ i ∈ R, ∀ b : Bool, γ i ≠ b → ∃ k < (side w b).1, (side w b).2 k = i
def Only (R : Finset ℕ) (γ : ℕ → Bool) (a : Col F) (β : Bool) :=
  On R a ∧ Colored R γ a β

variable {p : Rows}

theorem zero_away (v : On R a) (e : i ∉ R) : a i = 0 := by_contra fun h => e (v _ h)

theorem Only.lists (v : Only R γ a β) (z : Seen R γ p) :
    Lists (side p β).2 (side p β).1 a :=
  fun i hi => z i (v.1 i hi) β (v.2 i (v.1 i hi) hi)

theorem Only.minus (v : Only R γ a β) (w : Only R γ b β) (t : F) :
    Only R γ (a - t • b) β := by
  have q (i : ℕ) (e : (a - t • b) i ≠ 0) : a i ≠ 0 ∨ b i ≠ 0 := by
    by_contra! k
    simp [k] at e
  exact ⟨fun i h => (q i h).elim (v.1 i) (w.1 i),fun i hi h =>
    (q i h).elim (v.2 i hi) (w.2 i hi)⟩

theorem Only.common (v : Only R γ a β) (w : Only R γ b η)
    (e : a i ≠ 0) (d : b i ≠ 0) : β = η := by
  have u := v.2 i (v.1 i e) e
  have k := w.2 i (w.1 i d) d
  cases t : γ i <;> cases β <;> cases η <;> simp_all

abbrev Blend (F : Type) := Span × F × Col F × Col F

def blend (p : Blend F) : Vector F :=
  run (fun b => b.1.1) (fun y => y.1.1.2 y.2) (fun y =>
    y.1.2.2.1 (y.1.1.2 y.2) - y.1.2.1 * y.1.2.2.2 (y.1.1.2 y.2)) p

theorem mix {W : Rows} (p : Only R γ a β) (q : Only R γ b β)
    (z : Seen R γ (w:=W)) (t : F) :
    Data (blend (side W β,t,a,b)) (a - t • b) :=
  fill ((p.minus q t).lists z) (fun _ _ => rfl)

theorem quick_blend : Quick F (fun p : Blend F => p.1.1) blend :=
  quick_run (by circuit) (by circuit) (by circuit)

def clean (p : Span × Col F) : Vector F :=
  run (fun b => b.1.1) (fun y => y.1.1.2 y.2)
    (fun y => y.1.2 (y.1.1.2 y.2)) p

theorem clean_spec (v : Only R γ a β) (z : Seen R γ p) :
    Data (clean (side p β,a)) a :=
  fill (v.lists z) (fun _ _ => rfl)

theorem quick_clean : Quick F (fun p : Span × Col F => p.1.1) clean :=
  quick_run (by circuit) (by circuit) (by circuit)

def cap (u : ℕ) (a : Col F) : Col F := fun i => if i < u then a i else 0
def prefixRows (R : Finset ℕ) (u : ℕ) := R.filter (· < u)

theorem Only.cap (v : Only R γ a β) (u : ℕ) :
    Only (prefixRows R u) γ (WP.cap u a) β := by
  have q (i) (y : WP.cap u a i ≠ 0) : a i ≠ 0 ∧ i < u := by
    unfold WP.cap at y; split at y <;> simp_all
  exact ⟨fun i t => mem_filter.mpr ⟨v.1 _ (q i t).1,(q i t).2⟩,
    fun i hi t => v.2 _ (mem_filter.mp hi).1 (q i t).1⟩

end NR15.WP
