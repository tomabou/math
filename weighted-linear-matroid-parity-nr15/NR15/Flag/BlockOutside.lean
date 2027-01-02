import NR15.Flag.BlockPacket
import NR15.Root.Trim

/-! The small linear circuits operate on just the side and exceptional
inputs. Reading the correction source at a wire requires no extra
traversal of the heavy child. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Numerical
open NR53 NR15.Run NR15.Root DNS Finset RangeCheck
open NR15.Root.Flag Wires
variable {F I : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
    {ι : Type} {T : ι → ℝ}

namespace Packet

def outside (y : Wires.Flagged F) (a : Mem F) (p : ℕ) (o : Mem ℕ) : Packet F :=
  ((Wires.plain y,Choice.some (Wires.outside y)),(Wires.complete y.1,a),p,o)
def intersect (y : Wires.Flagged F) : Stack :=
  Stack.takeIf (Wires.palette y.1) (Wires.outside y) (Wires.outside y).1
def intersected (y : Wires.Flagged F) (a : Mem F) (p : ℕ) (o : Mem ℕ) : Packet F :=
  ((Wires.dense y,Choice.some (intersect y)),(Wires.complete y.1,a),p,o)

theorem pay_intersect {a : ι → Wires.Flagged F} (t : Budget T)
    (l : ∀ i, ((Wires.outside (a i)).1:ℝ) ≤ T i) :
    Paid F a (intersect ∘ a) T :=
  Stack.paid_take a (show Fixed F (Wires.outside (F:=F)) by circuit)
    (show Fixed F (fun z : Wires.Flagged F × ℕ => Wires.palette z.1.1 z.2) by circuit) t l

variable {e : I → ℕ} {w : Sequence I F} {v : I → F} {f : I → F} {m : Mem F} {j : ℕ}
    {χ : I → Bool} {prices : I → ℤ} {start : ℕ} {y : Wires.Flagged F}
    {H : Finset I} {q : I → I → F}
    {a : Mem F} {p : ℕ} {o : Mem ℕ}
    (c : Wires.Correct e χ prices start w y.1)
    (s : Wires.Small e χ H start w y q)
    (row : ∀ i, a (e i) = v i)
    (inj : Set.InjOn o (range (len y.1)))

include s in
theorem outside_keys :
    Choice.keys (outside y a p o).1.2 = residual e H y := s.other.1

include s in
theorem intersect_list :
    Stack.Lists (intersect y) ((residual e H y).filter fun j => Wires.palette y.1 j) :=
  DNS.Chain.take_lists s.other _

include s in
theorem intersect_keys :
    Choice.keys (intersected y a p o).1.2 = (residual e H y).filter fun j => Wires.palette y.1 j :=
  (intersect_list s).1

include c s row inj in
theorem valid_outside : Valid e (inScope e H y) w v (outside y a p o) := by
  refine ⟨?_,rfl,row,?_,c.full⟩
  · rw [outside_keys s]
    exact inj.mono sdiff_subset
  rw [outside_keys s]
  exact s.all

include c s row inj in
theorem valid_intersect :
    Valid e (inScope e H y ∩ {i | χ i = true}) w v (intersected y a p o) := by
  refine ⟨?_,rfl,row,?_,c.full⟩
  · rw [intersect_keys s]
    exact inj.mono (Subset.trans (filter_subset _ _) sdiff_subset)
  intro m g r j h u
  rw [Finset.mem_coe,intersect_keys s] at u
  exact s.black _ _ r j h (mem_filter.mp u)

end Packet
end NR15.Flag.Numerical
