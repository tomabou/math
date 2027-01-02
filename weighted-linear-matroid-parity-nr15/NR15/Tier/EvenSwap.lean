import NR15.Tier.Submatrix
import NR15.Tier.Trial

/-!
Delete the test during optimization. After the identity pairs have been
pivoted, reinstating it amounts to one border, in both colors. The full
odd responses before the pivot have one *common* linear embedding, so
testing independence commutes with the recovery.
-/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Ordinary
open Matrix Set Sum NR53.Skew
variable {F B W Y : Type} [Field F]
  {w : Bool} {U : Set B} {e : Y → W}

abbrev Both (B W : Type) := (B ⊕ B) ⊕ W

def swapAxes (w : Bool) : Option (Both B W) → Axes B W
  | none => entry w
  | some (inl i) => inl (inl i)
  | some (inr y) => inr (some y)

theorem swap_inj (w : Bool) : Function.Injective (swapAxes (B := B) (W := W) w) := by
  rintro (_ | (b|j)) (_ | (c|k)) h <;> cases w <;>
    simp [swapAxes, entry, extra] at h ⊢ <;> assumption

def toggles (U : Set B) (e : Y → W) : Set (Option (Both B W)) :=
  {i | match i with
    | none => True
    | some (inl (inl b)) | some (inl (inr b)) => b ∉ U
    | some (inr y) => y ∈ range e}

def copies (U : Set B) (w : Bool) (e : Y → W) :=
  tag U (w = true) (inr ∘ e)

theorem copies_inj (inj : Function.Injective e) :
    Function.Injective (copies U w e) := by
  rw [copies, tag_inj]
  exact ⟨fun _ _ h => inj (Sum.inr.inj h), fun _ _ => by simp [Set.mem_range]⟩

theorem swapped (U : Set B) (w : Bool) (e : Y → W) :
    swapAxes w '' toggles U e = chosen (copies U w e) := by
  ext i
  have img (i : Axes B W) :
      i ∈ swapAxes w '' toggles U e ↔ i = entry w ∨
        (∃ b ∉ U, i = inl (eRow b)) ∨ (∃ b ∉ U, i = inl (dRow b)) ∨
        (∃ y ∈ range e, i = inr (some y)) := by
    constructor
    · rintro ⟨_|((b|b)|y), h, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨b,h,rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨b,h,rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨y,h,rfl⟩))
    · rintro (rfl|⟨b,h,rfl⟩|⟨b,h,rfl⟩|⟨y,h,rfl⟩)
      · exact ⟨none,True.intro,rfl⟩
      · exact ⟨some (inl (inl b)),h,rfl⟩
      · exact ⟨some (inl (inr b)),h,rfl⟩
      · exact ⟨some (inr y),h,rfl⟩
  rw [img, copies]
  rcases i with ((b|b)|⟨⟩)|(_|y)
  · change _ ↔ inl (eRow b) ∉ range _
    rw [e_used]
    cases w <;> simp [entry, eRow, dRow, extra]
  · change _ ↔ inl (dRow b) ∉ range _
    rw [d_used]
    cases w <;> simp [entry, eRow, dRow, extra, mem_range]
  · change _ ↔ inl (extra B) ∉ range _
    rw [star_used]
    cases w <;> simp [entry, eRow, dRow, extra]
  · change _ ↔ inr none ∈ range _
    rw [trial_used]
    cases w <;> simp [entry, eRow, dRow, extra]
  · change _ ↔ inr (some y) ∈ range _
    rw [white_used]
    cases w <;> simp [entry, eRow, dRow, extra, mem_range]

def extend (w : Bool) (C : Matrix (B ⊕ B) W F) (g : Both B W → F) :
    Matrix (Rows B) (Option W) F := Matrix.of fun
  | inl i, some y => C i y
  | inl i, none => if w then -g (inl i) else 0
  | inr _, some y => if w then 0 else g (inr y)
  | inr _, none => 0

variable {C : Matrix (B ⊕ B) W F} {g : Both B W → F}

theorem border_extend (C : Matrix (B ⊕ B) W F) (mono : MonoTrial w g) :
    (bipartite (extend w C g)).submatrix (swapAxes w) (swapAxes w) =
      border (bipartite C) g := by
  ext i j
  rcases i with _|(b|y) <;> rcases j with _|(c|z) <;> cases w <;>
    simp [bipartite, fromBlocks, border, swapAxes, entry, extra, extend, mono.1, mono.2]

variable [Fintype B] [Fintype W] [DecidableEq B] [DecidableEq W]
  [Fintype (Sel U (w = true) Y)]

theorem swap_equiv (C : Matrix (B ⊕ B) W F) (mono : MonoTrial w g)
    (inj : Function.Injective e) :
    OnKernel (nullspace (bipartite (data (extend w C g) (copies U w e))))
      (padded (border (bipartite C) g) (toggles U e))
      ((lookup F (swapAxes w)).comp (project F (copies U w e)))
      ((lift (extend w C g) (copies U w e)).comp (gather F (swapAxes w))) := by
  have a := eliminate (extend w C g) (copies_inj (U := U) (w := w) inj)
  rw [active_eq, ← swapped] at a
  have p := padded_submatrix (bipartite (extend w C g)) (swap_inj w) (toggles U e)
  rw [border_extend C mono] at p
  exact a.trans p.symm

end NR15.Tier.Ordinary
