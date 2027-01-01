import WLMI.ThreadBits.SurveyEasy

/-! # Common heights of all scalar leaves of a labelled execution -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
namespace WLMI.ThreadBits.Scanning
open Twin (tree Instruction Value Link Program)
open WLMI.Model
variable {K X X' Y Y' U U' Z Z' : Type} [Field K] [DecidableEq K] {C : Machine K}
  {n m b k t l j i : ℕ} {a d e : Twin.Tree} {I : Link X X'} {J : Link Y Y'}
  {p : Cmd K X Y} {q : Cmd K X' Y'}


inductive At {A : Type} (z : A) : Value A → Prop
  | leaf : At z (.field z)
  | left {x} (h : At z x) : At z (.left x)
  | right {x} (h : At z x) : At z (.right x)
  | some {x} (h : At z x) : At z (.full x)
  | first {x y} (h : At z x) : At z (.prod x y)
  | second {x y} (h : At z y) : At z (.prod x y)
  | cell {m : ℕ} {v : Fin m → Value A} (i : Fin m) (h : At z (v i)) : At z (.array v)
  | entry {xs x} (e : x ∈ xs) (h : At z x) : At z (.stack xs)

variable {w : K} {x y : Value K} {v : Fin n → Value K} {xs : List (Value K)}

def Good (C : Machine K) (w : K) (k : ℕ) (x : Value K) :=
  ∀ z, At z x → C.g.short k (w*z)

theorem Good.mono (h : Good C w b x) (e : b ≤ k) : Good C w k x :=
  fun z hz => C.g.mono e (h z hz)

@[simp] theorem good_prod : Good C w k (.prod x y) ↔ Good C w k x ∧ Good C w k y :=
  ⟨fun h => ⟨fun z a => h z (.first a),fun z a => h z (.second a)⟩,by
    rintro ⟨h,g⟩ z a; cases a <;> first | apply h z; assumption | apply g z; assumption⟩

@[simp] theorem good_left : Good C w k (.left x) ↔ Good C w k x :=
  ⟨fun h z a => h z (.left a),by intro h z a; cases a; apply h z; assumption⟩

@[simp] theorem good_right : Good C w k (.right x) ↔ Good C w k x :=
  ⟨fun h z a => h z (.right a),by intro h z a; cases a; apply h z; assumption⟩

@[simp] theorem good_some : Good C w k (.full x) ↔ Good C w k x :=
  ⟨fun h z a => h z (.some a),by intro h z a; cases a; apply h z; assumption⟩

@[simp] theorem good_array : Good C w k (.array v) ↔ ∀ i, Good C w k (v i) :=
  ⟨fun h i z a => h z (.cell i a),by intro h z a; cases a with | cell i ha => exact h i z ha⟩

@[simp] theorem good_stack : Good C w k (.stack xs) ↔ ∀ x ∈ xs, Good C w k x :=
  ⟨fun h x e z a => h z (.entry e a),by intro h z a; cases a with | entry e ha => exact h _ e z ha⟩

@[simp] theorem good_field {z : K} : Good C w k (.field z) ↔ C.g.short k (w*z) :=
  ⟨fun h => h z .leaf,by rintro h _ ⟨⟩; exact h⟩

@[simp] theorem good_nat {i : ℕ} : Good C w k (.nat i) := by rintro _ h; cases h
@[simp] theorem good_int {i : ℤ} : Good C w k (.int i) := by rintro _ h; cases h
@[simp] theorem good_real {r : ℝ} : Good C w k (.real r) := by rintro _ h; cases h
@[simp] theorem good_bit {t : Bool} : Good C w k (.bit t) := by rintro _ h; cases h
@[simp] theorem good_empty : Good C w k .empty := by rintro _ h; cases h

theorem Good.pair (h : Good C w k x) (g : Good C w k y) :
    Good C w k (.prod x y) := good_prod.mpr ⟨h,g⟩

theorem Good.first (h : Good C w k (.prod x y)) : Good C w k x := (good_prod.mp h).1
theorem Good.second (h : Good C w k (.prod x y)) : Good C w k y := (good_prod.mp h).2

end WLMI.ThreadBits.Scanning
