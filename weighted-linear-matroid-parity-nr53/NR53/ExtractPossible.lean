import NR53.ExtractCarried
import NR53.RootMinor
import NR53.TakeUnits

/-! Every available root tie has a representation in the ordinary solver, including in a compact fan with pure pairs. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Recovery
open Matrix Finset Skew Skew.Fan Wedge Ordinary Force Rack
namespace Extract
variable {F U H : Type} [Field F] {N : ℕ}
  {D : Skew.Family F (Fin N) U} {R : Hubs D H} {S : Set H}
  {x : Loom F} {d : Fan (Fin N) (Fin x.a) (Fin x.h)}
  {a : ArrayFor d (Fin x.c) x.tray} {y : Answer}
  {ι : Fin x.c ⊕ Fin x.h → Fin N}
variable {r : ℕ} {L T : Selection r} {V : Selection x.r}
  {e : ↥L ≃ ↥(loose x.r x.k)} {u : ↥L → Fin N}

theorem Allocation.possible [Fintype U] (h : Allocation R S a ι)
    (m : ∀ i, singlesAt a (e i) = u i)
    (q : ∃ v, Mix (virtuals R) S v ∧ testAxes (matrixForm D.form) (removed u T) v ≠ 0) :
    a.reaches D.B (carry e T) := by
  obtain ⟨Y,k,r⟩ := (virtual_sets R S (removed u T)).mp q
  have g : Function.Injective (R.port Y) :=
    fun i j e => Sum.inr.inj (r.1 (a₁:=.inr i) (a₂:=.inr j) e)
  have t := Front.ports_balanced g
  have c : ∀ i ∈ Set.range (R.port Y), R.ofAxis i ∈ S := by
    rintro _ ⟨i,rfl⟩
    rw [R.port_tag]; exact k _ i.1.property
  refine ⟨carry_sub,{j | pureAt a (j,false) ∈ Set.range (R.port Y)},_,h.options c t,?_⟩
  rw [carried m,h.support_eq c t]
  have w : (↑(removed u T) : Set (Fin N)) ∪ Set.range (R.port Y) =
      Set.range (injectPorts R (removed u T) Y) := by
    ext i
    constructor
    · rintro (b|⟨j,rfl⟩)
      · exact ⟨.inl ⟨i,b⟩,rfl⟩
      · exact ⟨.inr j,rfl⟩
    · rintro ⟨i|i,rfl⟩
      · exact .inl i.property
      · exact .inr ⟨i,rfl⟩
  rw [w]
  exact r.2

end Extract
end NR53.Recovery
