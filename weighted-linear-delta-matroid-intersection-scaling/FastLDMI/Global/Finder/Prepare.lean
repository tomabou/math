import FastLDMI.Global.Finder.Push

/-! # Certified pure inputs for every local flag call -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Finder
open Polar Bundle Arms Arbor
noncomputable section

variable {V U G T I K J : Type} [Fintype V] [Fintype U] [Fintype G] [DecidableEq V]
    [DecidableEq U] [DecidableEq G] [Field K]
    {k : V} {g : V → G} {h : Heads g} {C : Change V K}
    {S : Table V K} {W : Finset V → Prop} {D : Finset V}
    {r f : V → K} {l : ℤ} {B : Matrix V V K}
    {a : Arms.Allowed g} {R : Table.Tables g K}
    {L : G → Type} {P : Rep V K}

namespace Shelf
variable {s : Shelf h K} {i : G} {x y : V} {d e : Finset V}
    {p q : ∀ i, s.Label i}


open Table

structure Preparatory (s : Shelf h K) (k : V) (B : Matrix V V K) (f : V → K) : Prop where
  unit : f k = 1
  alt : Alt B
  pure : s.slots.Pure (gram s.rows B)

theorem Preparatory.check (o : s.Preparatory k B f) (n : s.selected p ≠ ∅) (r : V → K) :
    armsTest h k (fuse k f B) r (s.flags.virtual p) ↔
      s.slots.Success (gram s.rows B) (s.rows *ᵥ f) (s.selected p) (s.rows *ᵥ eraseHub k r) :=
  s.kernel o.alt o.unit n (fun x =>
    n (o.pure.strict _ (allowed p) ((s.close _ _).mp x)))

theorem prepare (u : Join g R h B k f l)
    (v : Firm k ((node g R B k f).rise k l)) (m : s.flags.Exact (tests h K) (offer h R a))
    (off : ∀ i j, g i = g j → B i j = 0) :
    s.Preparatory k (tight (join g R).q B) (exactRow (join g R).q k f) := by
  have b := tight_alt u.alt (join g R).q
  refine ⟨u.ready.exact.unit,b,s.valid_slots,gram_alt _ b,s.no_inside ?_,?_⟩
  · intro i j t
    simp [tight_apply,off _ _ t]
  intro d w e
  obtain ⟨p,rfl⟩ := has w
  have q := u.neutral v m s.nonempty ((s.close _ _).mpr e)
  apply eq_empty_iff_forall_notMem.mpr
  intro x y
  exact ((select_iff (x := x) rfl).mp y).2 ((flag_zero _).mp (q _))

end Shelf

end
end FastLDMI.Global.Finder
