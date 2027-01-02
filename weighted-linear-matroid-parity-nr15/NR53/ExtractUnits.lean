import NR53.ScopePorts
import NR53.TierRoot

/-! Translate the remaining singles of an ordinary root answer into the physical axes of the prescribed set. The map uses the given labels of the ordinary array. -/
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

section

def singlesAt (a : ArrayFor d (Fin x.c) x.tray) (j : ↥(loose x.r x.k)) : Fin N :=
  a.free (.inr j)

def pureAt (a : ArrayFor d (Fin x.c) x.tray) (j : Fin x.c × Bool) : Fin N :=
  a.free (.inl j)

def fixed (a : ArrayFor d (Fin x.c) x.tray) (y : Answer) : Finset (Fin N) :=
  (univ.filter (fun j : ↥(loose x.r x.k) => j.val ∉ x.left y)).image (singlesAt a)

theorem fixed_iff {i : Fin N} : i ∈ fixed a y ↔
    ∃ j : ↥(loose x.r x.k), j.val ∉ x.left y ∧ singlesAt a j = i := by
  simp [fixed]

omit [Field F] in
theorem unit_inj : Function.Injective (singlesAt a) :=
  fun _ _ e => Sum.inr.inj (a.inj e)

theorem union :
    a.root (x.pureChoices y) (x.picked y) (x.left y) =
      (↑(fixed a y) : Set (Fin N)) ∪ support d (pureAt a) (x.pureChoices y) (x.picked y) := by
  ext i
  constructor
  · rintro (⟨j|j,t,rfl⟩|e)
    · exact .inr (.inl ⟨j,t,rfl⟩)
    · exact .inl (fixed_iff.mpr ⟨j,(mem_sdiff.mp (show j.val ∈ loose x.r x.k \ x.left y from t)).2,rfl⟩)
    · exact .inr (.inr e)
  · rintro (t|e)
    · obtain ⟨j,v,rfl⟩ := fixed_iff.mp t
      exact .inl ⟨.inr j,mem_sdiff.mpr ⟨j.property,v⟩,rfl⟩
    · rcases e with ⟨j,t,rfl⟩|s
      · exact .inl ⟨.inl j,t,rfl⟩
      · exact .inr s

end

/-! A valid partial ordinary answer already gives a regular root minor on a confined virtual support. Full optimality of the ordinary search is unnecessary. -/
section

structure Allocation (R : Hubs D H) (S : Set H) (a : ArrayFor d (Fin x.c) x.tray)
    (ι : Fin x.c ⊕ Fin x.h → Fin N) : Prop extends Scope R d (pureAt a) ι S where
  free : ∀ i, R.ofAxis (singlesAt a i) ∉ S

variable (h : Allocation R S a ι)
include h

theorem Allocation.excluded {i : Fin N} (m : i ∈ fixed a y) : R.ofAxis i ∉ S := by
  obtain ⟨j,_,rfl⟩ := fixed_iff.mp m
  exact h.free j

theorem Allocation.offered [Fintype U] (q : Loom.Offered a D.B y) :
    ∃ T, confined R S T ∧ invertible R (fixed a y) T ∧
      Set.range (injectPorts R (fixed a y) T) =
        a.root (x.pureChoices y) (x.picked y) (x.left y) := by
  obtain ⟨T,g,j,v⟩ := h.ports q.options (x.pureChoices y)
  have r : Set.range (injectPorts R (fixed a y) T) =
        a.root (x.pureChoices y) (x.picked y) (x.left y) := by
    rw [union,← v]
    ext i
    constructor
    · rintro ⟨i|i,rfl⟩
      · exact .inl i.property
      · exact .inr ⟨i,rfl⟩
    · rintro (m|⟨k,rfl⟩)
      · exact ⟨.inl ⟨i,m⟩,rfl⟩
      · exact ⟨.inr k,rfl⟩
  refine ⟨T,g,⟨?_,by rw [r];exact q.regular⟩,r⟩
  have d (i : ↥(fixed a y)) (k : ↥T × Bool) (e : i.val = R.port T k) : False :=
    h.excluded i.property (by rw [e,R.port_tag]; exact g _ k.1.property)
  rintro (i|i) (k|k) e
  · exact congrArg Sum.inl (Subtype.ext e)
  · exact (d i k e).elim
  · exact (d k i e.symm).elim
  · exact congrArg Sum.inr (j e)

end

end Extract

end NR53.Recovery
