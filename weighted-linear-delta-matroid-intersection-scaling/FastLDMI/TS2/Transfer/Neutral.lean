import FastLDMI.TS2.Transfer.Panel
import FastLDMI.Global.Finder.Purity

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2.Transfer
open Polar Bundle Arms Arbor Global Global.Finder Global.Badge
noncomputable section
set_option synthInstance.maxSize 1800
variable {V U G K : Type} [Fintype V] [DecidableEq V] [Field K]
  [Fintype U] [DecidableEq U] [Fintype G] [DecidableEq G]
  {P : Input V K} {B L M A : Matrix V V K} {q : V → ℤ} {x : Bed V K}
  {X : Info V K} {h b i j : V} {r f : V → K} {t D : Finset V} {l : ℤ}
  {y : Store V K} {g : V → G} {heads : Heads g} {s : Shelf heads K}

theorem mask_empty (a : s.slots.Allowed D) (m : s.mask D = ∅) : D = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro i t
  have b : i ∈ s.selected (s.read D) := by rwa [Shelf.read_ok a]
  refine ((Shelf.select_iff (i := g i) rfl).mp b).2 ((Shelf.flag_zero _).mp ?_)
  apply s.nonempty
  change s.flags.supports (s.read D) (g i) = ∅
  rw [← s.mask_at,m]
  ext; simp [Arms.parts]

theorem neutral (a : Surface P All x L) (d : Genuine.Open P All x L X)
    (p : Alt P.mat) (n : Honest P) :
    (board a d).slots.Pure (gram (board a d).rows (tight x.q x.B)) := by
  let z := board a d
  have r : Alt x.B := a.skew (Span.all V) p
  refine ⟨z.valid_slots,gram_alt _ (tight_alt r _),z.no_inside ?_,?_⟩
  · intro i j e
    have y : x.B i j = 0 := by
      change (x.B.submatrix id id) i j = 0
      rw [a.contact (Span.all V)]
      exact if_pos (name_eq.mp e)
    simp [tight_apply,y]
  intro D v g
  have q : Direct.Open z (cover P x L ∅) := by
    have y : flipPrice x.q ∅ = x.q := by ext; simp [flipPrice]
    unfold cover
    rw [y]
    exact table a d
  have b : accepts a.ports (gate x ∅) (z.flags.virtual (z.read D)) := by
    rw [gate,turn_nil,mul_one,z.close,Shelf.read_ok v]
    exact g
  obtain ⟨i,j,w⟩ := exact_at a p (fun _ k => (notMem_empty _ k).elim) q b
  exact mask_empty v (n _ i (by rwa [symmDiff_eq_union (disjoint_empty_right _),union_empty] at j) (by simpa [cost] using w))

theorem blank (a : Surface P All x L) (d : Genuine.Open P All x L X)
    (p : Alt P.mat) (n : Honest P) :
    (slots x X).Pure (X.contact x id) := by
  have e := neutral a d p n
  rw [board_slots,board_rows] at e
  exact e


end
end FastLDMI.TS2.Transfer
