import NR15.Flag.FringeShape

/-! A shape grows by prepending a whole layer of white pairs. The
pivot price is the only scalar needed from that layer. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Bundle
open NR53 NR15.Run NR15.Root.Flag Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {L : Type} [DecidableEq L] {N i j k n m : ℕ}
    {ι : Type} {T : ι → ℝ}
    {d : Ledger F N L}

namespace Fringe
variable {x : Packet} {u : Bool} {p q : ℤ} {a b k l : ℕ} {r : Mem ℤ}

variable {D : Ledger F N L} {C : ℕ → Fin N → F} {V : ℕ → Finset L}


namespace Shape
variable {E : Ledger F N L} {t : ℤ}

theorem extend (s : Shape d D (k+m) n C V r p q)
    (w : Shape D E k m C V r q t) : Shape d E k (m+n) C V r p t := by
  refine ⟨by rw [w.size,s.size,Nat.add_assoc],?_,?_⟩
  · intro i h
    rcases w.locate i with l|⟨j,l⟩
    · exact w.left i l
    have b := w.right i j l
    have u := s.left j (show j.val < n from by omega)
    rw [b.1,b.2.1,b.2.2.1,b.2.2.2,u.1,u.2.1,u.2.2.1,u.2.2.2,l,
      ← Nat.add_assoc,sub_add_cancel]
    exact ⟨rfl,rfl,rfl,rfl⟩
  intro i j h
  obtain ⟨u,z⟩ := s.exists_old j
  have b := w.right i u (show i.val = m+u.val by omega)
  have v := s.right u j z
  rw [b.1,b.2.1,b.2.2.1,b.2.2.2,v.1,v.2.1,v.2.2.1,v.2.2.2,sub_add_cancel]
  exact ⟨rfl,rfl,rfl,rfl⟩

end Shape
end Fringe
end NR15.Flag.Ordered.Bundle

