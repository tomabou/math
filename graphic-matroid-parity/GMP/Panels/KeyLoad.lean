import GMP.Panels.KeyVector
import GMP.Panels.KeyEcho

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u : ℕ} {y : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}
  {W : Finset (Node n m)}

open Sum GMP.Search.Names GMP.Shell.Meta
open scoped Classical

variable {J K : h.Peak} {p : h.Loose} {g : h.Group} {z : Fin n}

variable {v : h.Tile} {d : h.Draft} {q : Option (Node n m)}
variable {b c : Bool} {r w : Row n m}

open Face.Stair

variable {c₁ c₂ : h.Terminal} {p₁ p₂ : h.Plug} {C E : SignalSpace n m}

namespace Bag

variable {h} (B : h.Bag)


noncomputable def load (z : h.Terminal) : SignalSpace n m := h.audible z + B.secret z

structure Solves (z : h.Terminal) (C : SignalSpace n m) : Prop where
  here : B.Here C
  solves : ∀ x ∈ B.W, Harmonic.face t C x = B.load z x

theorem sum_load (run : Change.Lineage G.matrix s t h.code) (here : B.Here C)
    (kill : h.Killed C) (valid : B.Unused c₁) :
    ∑ y, C y * B.load c₁ y = ∑ i : ↥B.U, C i.val * B.vector c₁ i := by
  simp only [load,Pi.add_apply,mul_add,sum_add_distrib]
  rw [B.hear run here kill,B.secret_value run here kill,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by rw [← mul_add,B.vector_of valid]

theorem pin_key (nz : B.pin J j x ≠ 0) :
    ∃ busy : 0 < B.count (.inl J), j = B.count (.inl J) ∧ x = B.anchor J busy := by
  unfold pin at nz
  split at nz
  · next busy =>
    split at nz
    · exact ⟨busy,by assumption,by simpa [atom,eq_comm] using nz⟩
    contradiction
  contradiction

theorem killed_load (z : h.Terminal) (me : e ∈ t.dummy) : B.load z e.1 = 0 := by
  have off : h.audible z e.1 = 0 := by
    apply sum_eq_zero
    intro x _
    apply mul_eq_zero_of_right
    unfold distant
    split
    · next diff => exact Physical.zero (fun hit => diff ((h.tips e me).2.1 _ hit.symm).symm)
    rfl
  rw [load,Pi.add_apply,off,zero_add]
  rcases z with _|⟨J|p,j,E⟩|_ <;> try rfl
  by_contra nz
  obtain ⟨used,_,eq⟩ := B.pin_key (J := J) (j := j) nz
  exact h.untipped (B.scanned_anchor used).2.1 ⟨e,me,eq.symm⟩

theorem killed (sol : B.Solves c₁ C) : h.Killed C := fun e me =>
  (sol.solves _ (B.W_iff.mpr (.inr ⟨e,me,.inl rfl⟩))).trans (B.killed_load c₁ me)


end Bag
end GMP.Panels.FrozenChart

