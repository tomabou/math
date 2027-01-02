import NR53.GateCover
import NR53.PairCoverage
import NR53.GateActual
import NR53.GateProgram

/-! A resolution uses only its own children. Coverage is required precisely on the parts served by this node. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Force
open Matrix Finset Skew Skew.Fan Rack Ordinary
variable {F I A H P : Type} [Field F]
  {B : Matrix (Bool ⊕ I) (Bool ⊕ I) F} {ρ : Bool → Bool}
  {Q : Set Bool} {X : Set I}
open Front Hubs
variable {U G : Type} {n : ℕ}
  {D : Family F (Fin n) U} {R : Hubs D G} {z : Fin n → F} {T : Finset U}
  {d : Fan (Fin n) A H} {f : P × Bool → Fin n} {ι : P ⊕ H → Fin n}
  {L : Set P} {C : Set A} {Y : Set (Fin n)}
structure Scope (R : Hubs D G) (d : Fan (Fin n) A H) (f : P × Bool → Fin n)
    (ι : P ⊕ H → Fin n) (S : Set G) : Prop where
  full : ∀ i, R.ofAxis i ∈ S ↔ (∃ j, d.pos j = i) ∨ (∃ j, f j = i)
  axis : ∀ j, ticket R (d.pos j) = (ι (.inr (d.side j).1),(d.side j).2)
  direct : ∀ i b, ticket R (f (i,b)) = (ι (.inl i),b)
  separate : Function.Injective ι
  tip : Function.Injective R.tip

namespace Scope
variable {S : Set G} (h : Scope R d f ι S) (sub : ∀ x ∈ Y, R.ofAxis x ∈ S)
include h sub

theorem pure_mem (i : P) (b : Bool) :
    (ι (.inl i),b) ∈ ticket R '' Y ↔ f (i,b) ∈ Y := by
  constructor
  · rintro ⟨x,e,m⟩
    rcases (h.full x).mp (sub x e) with ⟨j,rfl⟩|⟨⟨j,c⟩,rfl⟩
    · simp [h.axis,h.separate.eq_iff] at m
    · simp [h.direct,h.separate.eq_iff] at m
      obtain ⟨rfl,rfl⟩ := m
      exact e
  · exact fun w => ⟨_,w,h.direct i b⟩

theorem shared_mem (i : H) (b : Bool) :
    (ι (.inr i),b) ∈ ticket R '' Y ↔ (i,b) ∈ d.side '' (d.pos ⁻¹' Y) := by
  constructor
  · rintro ⟨x,e,m⟩
    rcases (h.full x).mp (sub x e) with ⟨j,rfl⟩|⟨⟨j,c⟩,rfl⟩
    · simp [h.axis,h.separate.eq_iff] at m
      exact ⟨j,e,Prod.ext m.1 m.2⟩
    · simp [h.direct,h.separate.eq_iff] at m
  · rintro ⟨j,w,m⟩
    exact ⟨_,w,by rw [h.axis,m]⟩

theorem options (v : Balanced R Y) : Arraying.allowed d (d.pos ⁻¹' Y) := by
  constructor
  · intro i x j y e
    apply d.inj
    exact v.1 x y (by rw [h.axis,h.axis,e])
  · intro i
    rw [← h.shared_mem sub,← h.shared_mem sub]; exact v.2 _

theorem support_eq (v : Balanced R Y) :
    support d f {i | f (i,false) ∈ Y} (d.pos ⁻¹' Y) = Y := by
  have b (i : P) : f (i,false) ∈ Y ↔ f (i,true) ∈ Y := by
    rw [← h.pure_mem sub,← h.pure_mem sub]; exact v.2 _
  apply Set.Subset.antisymm
  · rintro _ (⟨⟨i,(_|_)⟩,u,rfl⟩|⟨j,y,rfl⟩)
    · exact u
    · exact (b i).mp u
    · exact y
  · intro x e
    rcases (h.full x).mp (sub x e) with ⟨j,rfl⟩|⟨⟨j,(_|_)⟩,rfl⟩
    · exact .inr ⟨j,e,rfl⟩
    · exact .inl ⟨(j,false),e,rfl⟩
    · exact .inl ⟨(j,true),(b j).mpr e,rfl⟩

end Scope

end NR53.Force
