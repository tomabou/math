import NR15.Tier.OriginLift
import NR53.PeelTest
import NR53.TrailCard

/-! A shear on the compressed board updates the lifted ordinary
vectors. On a two-axis branch it is an ordinary pair shear and so
fixes every closed exterior word. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Wire
open NR53 NR53.Phys NR53.Skew NR53.Wedge Classical Matrix Finset

variable {F I V : Type} [Field F] [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  {j : I} {c : I → F} {B : Matrix I I F}

def act (j : I) (c : I → F) (x : I → F) := x + (c ⬝ᵥ x) • axis F j

theorem at_center (j : I) (c x : I → F) : act j c x j = wiredPivot j c ⬝ᵥ x := by
  simp [act,wiredPivot,add_dotProduct,axis_dot,show axis F j j = 1 from by simp [axis]]

theorem off {i : I} (ne : i ≠ j) (c x : I → F) : act j c x i = x i := by
  simp [act,axis,ne]

theorem rebase_eq (j : I) (c x : I → F) : rebase j (wiredPivot j c) x = act j c x := by
  simp [rebase,act,wiredPivot,add_dotProduct,axis_dot]

theorem offset_eq (j : I) (c x : I → F) :
    offsetMap (fun _ => j) c x = act j c x := by
  rw [← rebase_eq]
  have g : offsetMap (fun _ => j) c = rebase j (wiredPivot j c) := by
    apply (Pi.basisFun F _).ext
    intro i
    rw [Pi.basisFun_apply]
    change offsetMap _ c (axis F i) = rebase _ _ (axis F i)
    rw [offset_axis,rebase_eq,act,dot_axis]
  rw [g]

theorem reverse (z : c j = 0) (x : I → F) : act j (-c) (act j c x) = x := by
  simp [act,dotProduct_add,dotProduct_smul,z]

theorem action (b : Alt B) (j : I) (c x : I → F) (i : I) :
    (singleShear j c B *ᵥ x) i =
      (B *ᵥ act j c x) i + c i * (B *ᵥ act j c x) j := by
  have y (k : I) : (B *ᵥ axis F j) k = B k j := dot_axis _ _
  rw [Board.shear_action]
  simp only [act,mulVec_add,mulVec_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,y,b.diagonal j]
  ring

theorem pairing (b : Alt B) (j : I) (c x y : I → F) :
    x ⬝ᵥ singleShear j c B *ᵥ y = act j c x ⬝ᵥ B *ᵥ act j c y := by
  have h : singleShear j c B *ᵥ y = B *ᵥ act j c y + (B *ᵥ act j c y) j • c :=
    funext fun i => (action b j c y i).trans (by simp [mul_comm])
  rw [h,dotProduct_add,dotProduct_smul,show act j c x = x + (c ⬝ᵥ x) • axis F j from rfl,add_dotProduct,smul_dotProduct,axis_dot,
    dotProduct_comm x c]
  simp only [smul_eq_mul,mul_comm]

theorem plug_pairing (l : I ↪ V) (C : Matrix I I F) (x y : V → F) :
    x ⬝ᵥ plug l C *ᵥ y = (x ∘ l) ⬝ᵥ C *ᵥ (y ∘ l) := by
  have e : plug l C *ᵥ y = embed l (C *ᵥ (y ∘ l)) := by
    funext i
    by_cases h : ∃ k, i = l k
    · obtain ⟨k,rfl⟩ := h
      rw [embed_at l.injective]
      have w : plug l C (l k) = embed l (C k) := by
        funext j
        rw [plug,of_apply,embed_at l.injective]
      change plug l C (l k) ⬝ᵥ y = C k ⬝ᵥ (y ∘ l)
      rw [w,dotProduct_comm,dot_embed,dotProduct_comm]
    rw [embed_out (not_exists.mp h)]
    apply sum_eq_zero
    exact fun _ _ => mul_eq_zero_of_left (plug_left (not_exists.mp h)) _
  rw [e,dot_embed]

theorem close_word {root : I → I} (z : c j = 0) (m : ∀ i, c i ≠ 0 → root i = root j)
    (l : List I) (e : Board.Saturated root {i | i ∈ l}) :
    Wedge.push (rebase j (wiredPivot j c)) (term F l) = term F l := by
  refine Spin.Fold.word_fixed (by simp [wiredPivot,z,axis]) ?_
  intro i h a
  by_cases b : i = j
  · rwa [← b]
  have w : c i ≠ 0 := by simpa [wiredPivot,axis,b,Ne.symm b] using a
  exact (e i j (m i w)).mp h

end NR15.Tier.Wire
