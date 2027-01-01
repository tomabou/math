import UScalar
import UShort
import Interface
import Peak

/-!
# A complete rank program in the working field

The algorithm sees only three dimensions, addresses of input cells
and addresses of the supplied or generated grid. The same code works
for all field elements, including every rational input length.
-/
set_option autoImplicit false
open Fintype
namespace SymbolicRank.Uniform
open Edmonds

def workFee (m n p : ℕ) :=
  rankFee (size m n p) n p (scalarFee m) + shortFee (size m n p)

theorem workFee_bound (m n p : ℕ) :
    workFee m n p ≤ 10^28 * ((size m n p + 1)^4 + n*p*(min n p+1)*(m+1)^11) := by
  unfold workFee rankFee shortFee
  rw [Nat.add_right_comm,Nat.mul_add (10^28)]
  apply Nat.add_le_add
  · rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by decide)
  · apply le_trans (Nat.mul_le_mul_left _ (scalarFee_bound m))
    exact le_of_eq (by ring)

theorem grid_ok (m : ℕ) : max 42 (Net.gridLimit (Fin m) + 1) ≤ gridSize m := by
  have h := gridSize_ok (Fin m)
  rwa [card_fin] at h

variable {m n p : ℕ}

namespace Job

def complete (A : Rect n p Slot) (B : Fin m → Rect n p Slot)
    (G : Fin (gridSize m) → Slot) : Job (Answer m n p) :=
  rankCert (size m n p) A B (G ∘ Fin.castLE (grid_three m))
    (scalar m G ((le_max_left _ _).trans (grid_ok m)))

end Job

namespace Checks
variable {F : Type} [Field F] [Height F] [DecidableEq F] [Infinite F]
    {s : Tape F} {b L : ℕ} {A : Rect n p Slot} {B : Fin m → Rect n p Slot}
    {u : Input m n p F} {G : Fin (gridSize m) → Slot} {g : Fin (gridSize m) → F}

theorem complete (a : s.Mat A u.A b) (v : ∀ i, s.Mat (B i) (u.B i) b)
    (r : u.rankTwo) (hg : s.Vec G g L) (ig : Function.Injective g) :
    Checks s (Job.complete A B G) (workFee m n p) (workHeight (size m n p) b L)
      (fun _ c => c.Valid u.A u.B (firstThree g)) := by
  obtain ⟨hi,hj,hk⟩ := sizes m n p
  have hm : m ≤ size m n p := by simpa only [card_fin] using hi
  have three : s.Vec (G ∘ Fin.castLE (grid_three m)) (firstThree g) L :=
    fun i => hg (Fin.castLE _ i)
  have solve := scalarForRank (B := entryHt (size m n p) b (scalarOut (size m n p) L))
    (card_fin m).le hm (grid_ok m) (gridSize_bound le_rfl) hg ig
  have cert := rankCert a v r hi hj hk three (subgrid_inj ig _) solve
  rw [card_fin,card_fin] at cert
  exact cert

end Checks
end SymbolicRank.Uniform

#print axioms SymbolicRank.Uniform.Job.complete
#print axioms SymbolicRank.Uniform.Checks.complete
