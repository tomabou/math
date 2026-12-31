import NR53.GroupFixed
import NR53.BookEdges

/-! The root port set is supplied by the ordinary request. Neither its mask nor the entries of its matrix are overwritten. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Recovery
open Finset Substitute Substitute.Pool NR53.Recovery.Labels
variable {F W : Type} [Field F] [DecidableEq F] {J K : Type*} {δ : ℝ}
open Force
namespace Book
variable {a : Argument F} {r : Panel.Reply} {P : Page F}
open Skew Skew.Hubs Wedge Wedge.Recover Groups Pins
variable {U H : Type} {D : Skew.Family F (Fin (size a)) U} {R : Hubs D H}
  {S : Set H} {π σ : Fin (size a) → ℤ}
  {i : Fin (size a)} {b : Bool}
variable {T : Finset U} {Z : Finset (Fin (size a))}

theorem root_table (h : RootFit (sheet a) R S Z T (input a).data)
    (e : root a = true) (q : ∀ i < size a, (selector a i).1 = 0) :
    RootFit (slate a) R S Z T (heavy a).data := by
  have s := h.dim
  have t := below a s.ge
  have u (i : Fin (size a)) : (slate a).used i.val = (sheet a).used i.val :=
    used_root s q (t i)
  have p (i : Fin (size a)) (l : (slate a).present i.val) : (sheet a).present i.val := by
    rcases l with b|b
    · exact .inl ((u i).symm.trans b)
    · exact .inr ((flex (r:=(heavy a).run) (b:=testRow a) (t i)).symm.trans b)
  have y (i : Fin (size a)) : (slate a).row i.val = (sheet a).row i.val := position s.ge i
  have m (i : Fin (size a)) : (slate a).num i.val = (sheet a).num i.val := num (t i)
  refine ⟨s,h.reserved,fun i => by rw [u];exact h.used i,h.valid,h.inside,?_,?_⟩
  · intro i j l k;rw [y,y]; exact h.zero i j (p i l) (p j k)
  · intro i j l k
    rw [y,y,m,m,on_root e]
    exact h.grid i j (p i l) (p j k)

end Book
end NR53.Recovery
