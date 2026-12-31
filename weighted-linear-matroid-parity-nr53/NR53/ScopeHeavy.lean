import NR53.ScopePorts
import NR53.ForceChosen

/-! The same heavy-child routine handles a single part at a time, with no requirement on the off-part entries. -/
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

variable [Fintype U] {S : Set G}
namespace Heavy
open Panel
variable {x : Heavy F} {v : Reply}
  {d : Fan (Fin n) (Fin x.count) (Fin x.h)} {f : Fin x.p × Bool → Fin n}
  {ι : Fin x.p ⊕ Fin x.h → Fin n}
  {row : Bool ⊕ Fin n → Bool} {num : Bool ⊕ Fin n → ℕ}
  {Z : Matrix (Bool ⊕ Fin n) (Bool ⊕ Fin n) F}

theorem Good.restricted (s : Good x v) (l : Fringe x d f row num Z)
    (a : Alt Z) (e : Scope.agrees R S Z (build D.B D.c z)) (h : Scope R d f ι S) :
    (v.1 = true ↔ ∃ T, Wedge.confined R S T ∧ R.success z T) ∧
    (v.1 = true → ∃ T, Wedge.confined R S T ∧ R.success z T ∧
      Set.range (R.port T) = support d f (mask x.p v.2.1) (mask x.count v.2.2)) := by
  obtain ⟨p,w⟩ := s _ _ _ _ _ l a
  have b := fun u => h.chosen ((h.same e).mp (w u))
  refine ⟨⟨fun y => ?_,fun ⟨_,c,m⟩ => ?_⟩,b⟩
  · obtain ⟨T,t,u,_⟩ := b y
    exact ⟨T,t,u⟩
  · obtain ⟨L,C,j⟩ := h.possible c m
    exact p.mpr ⟨L,C,(h.same e).mpr j⟩

end Heavy

end NR53.Force
