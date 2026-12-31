import Rank2.OnlineDelay.View
import Rank2.Online.Initial

/-!
Pay explicitly for the two finite ordinal dictionaries used to query
a component. The old panel is always read. Its logical work dominates
the lengths of both lists when there is a row, including the situation
where the panel contains no columns.
-/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineDelay
open Online OnlineRect Forest Forest.Stripe Meso Meso.Delay

variable {I J K : Type} [Fintype I] [Fintype J]
    {A B C D : Wire} [Field K] [DecidableEq K]

def indexSize (I J : Type) [Fintype I] [Fintype J] :=
  let i := Fintype.card I
  i + if i = 0 then 0 else Fintype.card J

theorem index_work (g : K → ℕ) (x : A K) (f : I → J → Code A Scalar) :
    indexSize I J ≤ ((Code.matrix f).run g x).work := by
  let w := fun i j => ((f i j).run g x).work
  change indexSize I J ≤ mass (fun i => mass (w i))
  rw [mass_eq]
  simp only [indexSize]
  split
  · omega
  · next hi =>
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hi)
    have hj := (card_mass (w i)).trans (Finset.single_le_sum (f:=fun i => mass (w i))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
    omega

theorem left_work (g : K → ℕ) (x : A K) (op : Code (Both B C) D)
    (p : Code A B) (q : Code A C) :
    (p.run g x).work ≤ ((Code.call op p q).run g x).work := by
  rw [Code.call,Code.run,Run.bind_work,Code.run,Run.bind_work]
  omega

variable [Address I] [Address J] [Listing I] [Listing J]

@[noinline,nospecialize] def partIndexed
    (R : UniformMM.Config) (m n p b a s : ℕ) (r : I → Line m) (l : J → Line m)
    (hi : Listing.fee I ≤ 32) (hj : Listing.fee J ≤ 32) :
    EC (OnlineRect.part R m n p b a s r l) 65537 22528 := by
  refine ((partEC R m n p b a s r l hi hj).indices (indexSize I J) ?_).up (by decide)
  intro L _ _ h x
  unfold OnlineRect.part View.showAt
  refine le_trans ?_ (left_work h x _ _ _)
  exact index_work h x _

end Rank2.OnlineDelay

