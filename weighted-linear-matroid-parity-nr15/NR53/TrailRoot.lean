import NR53.TrailNames
import NR53.TrailColor
import NR53.WireOutput

/-! Terminal readout with a witness for interior column positions. The program may discard both the coordinates and all interior vertices. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Phys
open Matrix Finset Module Skew Classical
variable {F I V E : Type} [Field F] [Fintype I] [Fintype V] [Fintype E]
  {r p h : ℕ} {A : Mat F r p} {J K : Selection p} {w : Fin p → ℤ}

variable [DecidableEq V] {T : Board F I E V} {s u z : I → ℤ} {a root : I → I}
  {M : Matrix I I F → Matrix I I F} {B : Matrix I I F} {f : Fin p × Bool ≃ I}
variable {D : Trail V}

omit [Fintype I] in
theorem AtRoot.saturated (q : ∀ i k, root (f i) = root (f k) → i.1 = k.1)
    (J K : Selection p) : Board.Saturated root (f '' exchanged J K) := by
  intro i k e
  obtain ⟨i,rfl⟩ := f.surjective i
  obtain ⟨k,rfl⟩ := f.surjective k
  simp only [Set.mem_image,Equiv.apply_eq_iff_eq,exists_eq_right,exchanged,Set.mem_ofPred_eq,q i k e]

theorem AtRoot.interior (q : AtRoot A J w f s u z root a M B)
    (v : ∀ i k, root (f i) = root (f k) → i.1 = k.1)
    (c : T.Sound D s u root a z M) (d : Fin h ≃ Option E) :
    ((T.finish z B).read f d).Interior (D.extend (T.dark z) 1) A J w := by
  have t := c.colors q.legal q.color
  refine ⟨t.reindex d q.side q.paired,t.row_one,?_,c.even_finish B,?_⟩
  · intro i
    exact (c.pairFee (f (i,false)) (f (i,true)) (f.injective.ne (by simp))
      (q.paired _ _ rfl)).trans (q.fee i)
  intro K
  rw [FieldBook.keepAt,FieldBook.read_keep]
  exact (c.terminal q.legal.alt _ (saturated v J K)).trans (q.bases K)

end NR53.Phys
