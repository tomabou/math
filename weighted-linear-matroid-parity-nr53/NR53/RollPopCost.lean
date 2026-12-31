import NR53.RollData
import NR53.Cabinet

/-! Scalar implementation of the selection, stack pop and the
new axis labels. The three arrays of a layer are charged in full. -/
set_option autoImplicit false
namespace NR53.Phys.Roll
open Matrix Finset Skew Skew.Hubs Front
variable {F : Type} [Field F] {n : ℕ}
variable [DecidableEq F] {X : Type}
  {x : X → Layer F} {f : X → File F} {y : X → Page F}
  {i j e : X → ℕ} {u v : X → Addr} {b : X → Bool}

def span (x : Layer F) : ℝ := x.1.1.1+1

omit [DecidableEq F] [Field F] in
theorem enough : Budget (span (F := F)) := fun x => by simp [span]

theorem depth_cost : Paid F (@id (Layer F)) depth span := by
  have a := Fixed.var (F := F) (X := Layer F)
  have z := Fixed.var (F := F) (X := Layer F × ℕ)
  exact a.fst.fst.fst.sumN (z.fst.snd.snd.get z.snd).snd.fst id enough
    (fun i => by simp [span])

theorem bill_adjust (q : Fixed F i) (w : Fixed F j) (l : Fixed F e) :
    Fixed F (fun k => adjust (i k) (j k) (e k)) := by
  apply Fixed.by_test (q.eq w) _ l.asInt
  exact ((Fixed.int 0).minus l.asInt).congr (fun _ => zero_sub _)

end NR53.Phys.Roll
