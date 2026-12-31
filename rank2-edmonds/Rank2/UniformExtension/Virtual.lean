import Rank2.UniformExtension.GateBounds
import Rank2.UniformExtension.Meter

/-! Direct interpreter for the finite source language. The auxiliary
state E records which common spectral coordinates still agree with all
branches taken so far. The item relation for a scalar is exactly See. -/
set_option autoImplicit false
namespace Rank2.UniformExtension.Virtual
open UniformMM

abbrev State (n : ℕ) (K : Type) := Array2 K n n

@[reducible] def Repr (n : ℕ) (K : Type) : Shape → Type
  | .num => State n K
  | .index => ℕ
  | .flag => Bool
  | .arr k a => Vector (Repr n K a) k
  | .pair a b => Repr n K a × Repr n K b

variable {n : ℕ} {K L α β : Type}
abbrev Act (n : ℕ) (K α : Type) := State n K → Meter (State n K × α)

def give (a : α) : Act n K α := fun E => ⟨(E,a),8⟩

def chain (p : Act n K α) (q : α → Act n K β) : Act n K β := fun E =>
  let r := p E
  let s := q r.val.2 r.val.1
  ⟨s.val,r.work+s.work+8⟩

def toll (p : Act n K α) : Act n K α := fun E =>
  let r := p E
  ⟨r.val,r.work+8⟩

variable [Field K] [Field L]
abbrev Spectrum (n : ℕ) (K L : Type) [Field K] [Field L] :=
  Extension.Spectrum (Fin n) K L

def Linked (s : Spectrum n K L) (i : Fin n) :
    (a : Shape) → Repr n K a → a.V L → Prop
  | .num, x, y => s.See i (graph x) y
  | .index, x, y => x = y
  | .flag, x, y => x = y
  | .arr _ a, x, y => ∀ j, Linked s i a (x.get j) (y.get j)
  | .pair a b, x, y => Linked s i a x.1 y.1 ∧ Linked s i b x.2 y.2

abbrev Link (s : Spectrum n K L) (a : Shape) := fun i => Linked s i a

def Follows (s : Spectrum n K L) (E : State n K) (a : Shape)
    (x : Repr n K a) (u : Fin n → a.V L) :=
  ∀ i, s.Live (graph E) i → Linked s i a x (u i)

structure Check (s : Spectrum n K L) (c : ℕ)
    (R : Fin n → α → β → Prop) (E : State n K)
    (p : Act n K α) (t : Fin n → Run β) (b : ℕ) : Prop where
  valid : s.Valid (graph (p E).val.1)
  trace : ∀ i, s.Live (graph (p E).val.1) i →
    s.Live (graph E) i ∧ R i (p E).val.2 (t i).val ∧ (p E).work ≤ b+c*(t i).work

namespace Check
variable {a : Shape} {c b b' : ℕ} {s : Spectrum n K L} {E : State n K}
    {R : Fin n → α → β → Prop} {p : Act n K α} {t : Fin n → Run β}
    {X Y : Type}

theorem widen (h : Check s c R E p t b) (hb : b ≤ b') : Check s c R E p t b' := by
  refine ⟨h.valid,fun i hi => ?_⟩
  obtain ⟨hl,hr,hw⟩ := h.trace i hi
  exact ⟨hl,hr,hw.trans (Nat.add_le_add_right hb _)⟩

theorem keep (h : Check s c R E p t b)
    {x : Repr n K a} {u : Fin n → a.V L} (h₀ : Follows s E a x u) :
    Follows s (p E).val.1 a x u :=
  fun i hi => h₀ i (h.trace i hi).1

theorem keepVal {q : Act n K (Repr n K a)} {v : Fin n → Run (a.V L)}
    (h : Check s c (Link s a) E q v b) :
    Follows s (q E).val.1 a (q E).val.2 (fun i => (v i).val) :=
  fun i hi => (h.trace i hi).2.1

theorem attach (h : Check s c R E p t b) :
    Check s c R E (toll p) t (b+8) := by
  refine ⟨h.valid,fun i hi => ?_⟩
  obtain ⟨hl,hr,hw⟩ := h.trace i hi
  exact ⟨hl,hr,by dsimp only [toll];omega⟩

theorem follow (h : Check s c R E p t b)
    {q : α → Act n K X} {u : Fin n → β → Run Y} {S : Fin n → X → Y → Prop}
    (k : Check s c S (p E).val.1 (q (p E).val.2) (fun i => u i (t i).val) b') :
    Check s c S E (chain p q) (fun i => (t i).bind (u i)) (b+b'+8) := by
  refine ⟨k.valid,fun i hi => ?_⟩
  obtain ⟨hl,hr,hw⟩ := k.trace i hi
  obtain ⟨hl',_,hw'⟩ := h.trace i hl
  refine ⟨hl',hr,?_⟩
  simp only [chain,Run.bind_work,Nat.mul_add]
  omega

theorem simple {x : α} (he : s.Valid (graph E))
    (hx : ∀ i, s.Live (graph E) i → R i x (t i).val) :
    Check s c R E (give x) t 8 :=
  ⟨he,fun i hi => ⟨hi,hx i hi,Nat.le_add_right ..⟩⟩

end Check

end Rank2.UniformExtension.Virtual
