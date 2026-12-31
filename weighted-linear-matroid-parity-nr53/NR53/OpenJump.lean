import NR53.OpenBid

/-! P.11.3 at an opening endpoint. No extra unit of time is
needed for the opening or for the possibly simultaneous ties. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Skew.Hubs
open Matrix Finset Classical Stages
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I]
  [Fintype U] {D : Family F I U} {R : Hubs D H} {E : R.Resolution}
  {i j : I} {k l : H}
  {V G : Type} [Fintype V] {C : Family F I V} {S : Hubs C G}
  {g : Guide E}
  {B : Matrix I I F} {c : I → F} {p : I → ℤ} {u : ℤ} {t : ℕ}
open Wedge

variable {U' H' : Type} [Fintype U'] {D' : Family F I U'} {T : Hubs D' H'}
  {f : H' → G} {o : G → Prop}

namespace EndTime
variable [Fintype G] (h : EndTime g S B c p u t) {d : I → ℕ}
  {P : H' → FamilyOut F I} {A : Form F (I → F)}
  {s : I → ℤ} {z : I → F} {r : ℤ}
  {k : I → I} {b : I → F}
include h

omit [Fintype U'] in
theorem opened_jump (e : g.Safe B c p u d t)
    (l : Opening T S)
    (q : SplitForm S.ofAxis A (matrixForm (g.outside_alt h.scene.alt)))
    (par : ∀ i, f (T.ofAxis i) = S.ofAxis i)
    (a : Release S g.sign (Opening.pieces l f))
    (v : SplitForm.Exact (g.advance p t) s q l)
    (m : Shear (g.advance p t) s k b q.lift)
    (o : ∀ i, s i % 2 = 1)
    (y : Shape T (g.advance p t) s P)
    (j : Bid p u z r) :
    ∃ w, Bid (g.advance p t) (u-t) (q.adj (g.pullRow z)) w ∧
      Jump (Costs (Join P Set.univ) A (q.adj (g.pullRow c)) (q.adj (g.pullRow z))) t r w := by
  obtain ⟨w,hz⟩ := bid_exists (g.advance p t) (u-t)
    (g.pull_ne (show z ≠ 0 from by
      obtain ⟨i,n,_⟩ := j.2; rintro rfl; exact n rfl))
  refine ⟨w,m.quote hz,?_⟩
  rw [← SplitForm.charged (q := q) (l := l) y par o]
  exact h.jump e a (SplitForm.realized v y f) j hz

end EndTime
end NR53.Skew.Hubs
