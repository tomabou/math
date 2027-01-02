import NR15.Flag.ShelfLine

/-! Linear-time transfer of a complete roster. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Bottom
open NR53 NR53.Phys NR53.Phys.Bands NR15.Run Finset NR15.Tier NR15.Root.DNS Numerical
open scoped Classical
variable {F X : Type} [Field F] [DecidableEq F] {ι : Type} {T : ι → ℝ}
   {w : X → Place F} {j : X → ℕ} {u : X → Station F}
   (b : Fixed F w) (d : Fixed F j) (l : Fixed F u)


def starter : Mem Deck.Entry := fun _ =>
  ((0,false,0),(0,fun _ => 0),(fun _ => false),(fun _ => 0),fun _ => 0)

theorem starter_fixed : Fixed F (fun _ : X => starter) := by
  exact (((Fixed.num 0).pair ((Fixed.bit false).pair (Fixed.int 0))).pair
    (((Fixed.num 0).pair (Fixed.num 0).empty).pair
      ((Fixed.bit false).empty.pair ((Fixed.int 0).empty.pair (Fixed.num 0).empty)))).empty

def setup (z : Query F) := sizeOfCard z.1 (atRow z)
def charge (u : Station F) := ∑ j ∈ range (roster u).1, (setup (u,j)+1)

theorem cheap (u : Station F) : charge u ≤ Deck.length (rows u) := by
  apply sum_le_sum
  intro j m
  have h : atRow (u,j) ∈ RangeCheck.support (roster u) := mem_image_of_mem _ m
  have y : (rows u).2 (atRow (u,j)) = line u (atRow (u,j)) := Stack.spread_on h
  change sizeOfCard u (atRow (u,j)) + 1 ≤ Deck.size ((rows u).2 (atRow (u,j))) + 1
  rw [y]
  exact Nat.le_succ _

theorem paid_rows {a : ι → Station F} (t : Budget T)
    (r : ∀ i, (Deck.length (rows (a i)):ℝ) ≤ T i) :
    Paid F a (rows ∘ a) T := by
  have p : Fixed F (roster (F:=F)) := by circuit
  exact (p.paid a t).pair (priced_inner (d:=setup) p.fst starter_fixed paid_update t
    fun i => (Nat.cast_le.mpr (cheap (a i))).trans (r i))

end NR15.Flag.Ordered.Bottom
