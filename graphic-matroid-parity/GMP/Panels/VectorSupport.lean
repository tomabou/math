import GMP.Panels.Vector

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


open scoped Matrix

theorem K0_eq : h.K0 = Pf.contact (GMP.Search.Ordered.Input.initial G.matrix s) := rfl

theorem K0_symm (x y : Node n m) : h.K0 x y = h.K0 y x :=
  Pf.bit_symmetric (GMP.Search.Ordered.Input.initial G.matrix s) x y

theorem original_iff :
    x ∈ h.original Q ↔ ∃ p ∈ Q, ∃ b, x = .inl (p,b) := by
  simp only [original,mem_union,mem_image]
  constructor
  · rintro (⟨p,m,rfl⟩|⟨p,m,rfl⟩)
    · exact ⟨p,m,false,rfl⟩
    · exact ⟨p,m,true,rfl⟩
  rintro ⟨p,m,b,rfl⟩
  cases b
  · exact Or.inl ⟨p,m,rfl⟩
  · exact Or.inr ⟨p,m,rfl⟩

theorem original_real {p : Fin m} :
    .inl (p,b) ∈ h.original Q ↔ p ∈ Q := by simp [h.original_iff]

theorem surface_eq (Q : UMP.Selection m) :
    h.surface Q = h.original Q ∪ t.dummy.biUnion (fun e => {e.1,e.2}) := by
  ext x
  rw [h.surface_iff,mem_union,h.original_iff]
  simp [OnDummy]

namespace Bag

variable {h} (B : h.Bag)

theorem vector_eq (z : h.Terminal) (x : ↥B.U) :
    B.vector z x = (h.K0 *ᵥ h.stencil z) x.val + B.offset z x.val := by
  rw [vector,Matrix.mulVec,dotProduct]
  exact congrArg (· + B.offset z x.val) (sum_congr rfl
    (fun i _ => by rw [mul_comm,h.K0_symm]))

theorem local_sub (J : h.Peak) : B.localPositions J ⊆ B.U := by
  intro x e
  obtain ⟨p,t,b,rfl⟩ := h.original_iff.mp e
  exact mem_union_left _ (h.original_real.mpr (mem_inter.mp t).1)

theorem following_sub (busy : B.following J j x ≠ 0) : x ∈ B.localPositions J := by
  unfold following at busy
  split at busy
  · split at busy
    · exact (by assumption : j = B.count (.inl J) ∧ x ∈ _).2
    contradiction
  contradiction

theorem offset_mem (nz : B.offset c₁ x ≠ 0) : x ∈ B.U := by
  rcases c₁ with _ | ⟨J|p,j,C⟩ | ⟨J|p,j,C⟩ | z
  · exact (nz rfl).elim
  · exact B.local_sub _ (B.following_sub nz)
  · exact (nz rfl).elim
  · simp only [offset] at nz
    split at nz
    · exact B.local_sub J (by assumption)
    contradiction
  · exact (nz rfl).elim
  exact (nz rfl).elim

end Bag
end GMP.Panels.FrozenChart
