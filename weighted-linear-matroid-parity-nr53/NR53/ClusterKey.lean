import NR53.FixedLogic
import UMP.RootStack

/-! Every failed descent merges into the class of the first incident
row, even when the selected pair starts at beta. A single temporary
array of bits implements these updates before one final linear pass. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ladder
open UMP.Root UMP.Root.UnitStep UMP.Root.UnitStep.Stack
variable {F R J T S : Type} [Field F] [DecidableEq F]
  {X : Type} {I : Type*} {U : I → ℝ}

abbrev Paint := Mem ℕ × Mem Bool × ℕ

def key (z : Paint) (i : ℕ) :=
  if z.2.1 (z.1 i) then z.2.2 else z.1 i

def beginPaint (c : Mem ℕ) (a : ℕ) : Paint :=
  (c,store (fun _ => false) (c a) true,c a)

def joinPaint (z : Paint) (e f : ℕ) : Paint :=
  (z.1,store (store z.2.1 (z.1 e) true) (z.1 f) true,key z e)

structure Inks (z : Paint) (a : ℕ) : Prop where
  atRoot : z.2.1 (z.1 a) = true
  atName : z.2.1 z.2.2 = true

variable {z : Paint} {a e f : ℕ}

theorem begins (c : Mem ℕ) (a : ℕ) : Inks (beginPaint c a) a :=
  by constructor <;> simp [beginPaint]

theorem key_begins (c : Mem ℕ) (a i : ℕ) : key (beginPaint c a) i = c i := by
  by_cases h : c i = c a
  · simp [key,beginPaint,h]
  · simp [key,beginPaint,store,h]

theorem Inks.join (h : Inks z a) (e f : ℕ) : Inks (joinPaint z e f) a := by
  have marked (i : ℕ) (p : z.2.1 i = true) :
      (joinPaint z e f).2.1 i = true := by
    simp [joinPaint,store,p]
  refine ⟨marked _ h.atRoot,?_⟩
  change (joinPaint z e f).2.1 (key z e) = true
  unfold key
  split
  · exact marked _ h.atName
  · simp [joinPaint,store]

theorem Inks.root (h : Inks z a) : key z a = z.2.2 := by simp [key,h.atRoot]

theorem Inks.join_key (h : Inks z a)
    (meets : key z e = key z a ∨ key z f = key z a) (i : ℕ) :
    key (joinPaint z e f) i = if key z i = key z f then key z e else key z i := by
  have same (j : ℕ) (g : z.1 i = z.1 j) : key z i = key z j := by simp [key,g]
  change (if (joinPaint z e f).2.1 (z.1 i) then key z e else z.1 i) = _
  by_cases he : z.1 i = z.1 e
  · rw [same e he,he]
    simp [joinPaint,store]
  by_cases hf : z.1 i = z.1 f
  · rw [same f hf,hf]
    simp [joinPaint]
  rw [show (joinPaint z e f).2.1 (z.1 i) = z.2.1 (z.1 i) by simp [joinPaint,store,he,hf]]
  by_cases bi : z.2.1 (z.1 i) = true
  · have u : key z i = key z a := by rw [h.root];simp [key,bi]
    rw [ite_eq_left bi,u]
    rcases meets with hx|hx <;> simp [hx]
  · have ne : key z i ≠ key z f := by
      simp only [key,ite_eq_right bi]
      split
      · intro hx
        exact bi (hx.symm ▸ h.atName)
      · exact hf
    rw [ite_eq_right ne]
    exact ite_eq_right bi |>.trans (show z.1 i = key z i by simp [key,bi])

end NR53.Ladder
