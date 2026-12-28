import GMP.Panels.DecodeQuiet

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

open Harmonic Matrix

variable {b₀ c₀ : Bit}


abbrev Fork (_h : FrozenChart G s t k a) := ↥t.dummy

noncomputable def hollow : Matrix h.Fork h.Fork Bit :=
  Matrix.of fun e f => Pf.contact t e.val.1 f.val.2

noncomputable def injectAt (which : h.Fork → Node n m) (L : h.Fork → Bit)
    (x : Node n m) := ∑ e, L e * atom (which e) x

theorem inject_hit {which : h.Fork → Node n m} {L : h.Fork → Bit}
    (nz : h.injectAt which L x ≠ 0) : ∃ e, x = which e := by
  obtain ⟨e,_,a⟩ := exists_ne_zero_of_sum_ne_zero nz
  refine ⟨e,?_⟩
  have hit := right_ne_zero_of_mul a
  simpa [atom,eq_comm] using hit

theorem inject_face (which : h.Fork → Node n m) (L : h.Fork → Bit) (x : Node n m) :
    face t (h.injectAt which L) x = ∑ e, Pf.contact t x (which e) * L e := by
  simp only [face,injectAt,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  simp [atom]

theorem bud_inj : Function.Injective (fun e : h.Fork => e.val.2) := by
  rintro ⟨e,me⟩ ⟨f,mf⟩ eq
  obtain ⟨j,b,rfl⟩ := h.dummy me
  obtain ⟨k,c,rfl⟩ := h.dummy mf
  simp at eq
  obtain ⟨rfl,rfl⟩ := eq
  rfl

theorem inject_bud (L : h.Fork → Bit) (e : h.Fork) :
    h.injectAt (fun f => f.val.2) L e.val.2 = L e := by
  unfold injectAt
  rw [sum_eq_single e]
  · simp [atom]
  · intro f _ ne
    simp [atom,show f.val.2 ≠ e.val.2 from fun r => ne (h.bud_inj r)]
  simp

end GMP.Panels.FrozenChart

