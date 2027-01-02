import NR53.FastRoot
import NR53.SoloRun

/-! The actual enumeration used by Route puts the starting
basis in the natural order, including both the fixed pairs and all
remaining singletons. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Rack
open Matrix Finset Module Ordinary Skew
variable {F : Type} [Field F] {r p k : ℕ} {I : Type*}

section

theorem range_ids (f : ℕ → Bool) (a b : ℕ) (h : ∀ i<r, f i ↔ a ≤ i ∧ i<b) :
    (enumerate f r).1 = min r b - a ∧
      ∀ j < min r b - a, (enumerate f r).2 j = a+j := by
  induction r with
  | zero => simp [enumerate,scan]
  | succ r ih =>
    obtain ⟨l,u⟩ := ih (fun i h' => h i (by omega))
    change (if f r then pushId r (enumerate f r) else enumerate f r).1 = _ ∧
      ∀ j < _, (if f r then pushId r (enumerate f r) else enumerate f r).2 j = _
    have v := h r (Nat.lt_succ_self _)
    split
    · rename_i t
      obtain ⟨g,w⟩ := v.mp t
      refine ⟨by rw [pushId];dsimp;omega,fun j hj => ?_⟩
      change store _ _ _ j = _
      by_cases e : j=(enumerate f r).1
      · rw [e,store_same];omega
      · rw [store_other _ _ e];exact u j (by omega)
    · rename_i t
      have := mt v.mpr t
      exact ⟨by omega,fun j hj => u j (by omega)⟩

variable (x : Tray F) (w : Sized x.1.1 x.1.2.1 x.1.2.2)

include w in
theorem ordered_pairs :
    (roster (program x)).1.1 = x.1.2.2 ∧
    ∀ j<x.1.2.2, (roster (program x)).1.2 j = j := by
  have v : ∀ i<x.1.2.1, (program x).2.1 i ↔ 0 ≤ i ∧ i<x.1.2.2 := by
    intro i h;simp [program,h]
  simpa only [min_eq_right w.cols,Nat.sub_zero,Nat.zero_add] using!
    range_ids (program x).2.1 0 x.1.2.2 v

theorem ordered_units :
    ∀ j<x.1.1-2*x.1.2.2, (roster (program x)).2.1.2 j = 2*x.1.2.2+j := by
  have v : ∀ i<x.1.1, (program x).2.2 i ↔ 2*x.1.2.2 ≤ i ∧ i<x.1.1 := by
    intro i h;simp [program,h]
  simpa only [min_self] using! (range_ids (program x).2.2 (2*x.1.2.2) x.1.1 v).2

include w in
theorem unit_block :
    block x.1.1 x.1.1 (basic (program x).1 (roster (program x))) = 1 := by
  unfold basic
  change block x.1.1 x.1.1 (rectangle x.1.1 x.1.1 _) = _
  rw [block_rect]
  ext i j
  obtain ⟨k,p⟩ := ordered_pairs x w
  change basicCell (program x).1 (roster (program x)) i.val j.val = _
  simp only [basicCell,k,one_apply,Fin.ext_iff]
  split
  · rename_i t
    rw [p _ (by omega),show 2*(j.val/2)+j.val%2 = j.val by omega]
    have m := w.cols
    change rectangle x.1.1 (2*x.1.2.1) (Rack.value x) i.val j.val = _
    rw [rectangle_in _ i.isLt (show j.val<2*x.1.2.1 by omega),Rack.value,ite_eq_left t]
  · rw [ordered_units x _ (by omega),show 2*x.1.2.2+(j.val-2*x.1.2.2) = j.val by omega]

end

/-! Preparing an entry for a truncated ordinary run at a weighted
root never requires an initial inversion. The chart is the already
written rectangular input, even at its unused addresses. -/
section
variable [DecidableEq F]

theorem initial_coords (x : Tray F) (w : Sized x.1.1 x.1.2.1 x.1.2.2) :
    coords (program x).1 (roster (program x)) = (program x).1.2.1 := by
  let C := (program x).1.2.1
  let n := x.1.1
  let m := n+2*x.1.2.1
  let A := basic (program x).1 (roster (program x))
  have l : block n n A = 1 := unit_block x w
  have z := Elim.invert_spec n A
  have e : block n n (Elim.invert n A).2 = 1 := by
    rw [z.2 (z.1.mpr (l.symm ▸ isUnit_one)),l,inv_one]
  have p : block n m (wide ((n,n),(Elim.invert n A).2,C) m) = block n m C := by
    rw [block_wide,e,Matrix.one_mul]
  change wide ((n,n),(Elim.invert n A).2,C) m = C
  calc
    _ = rectangle n m C := by
      unfold wide
      apply rectangle_congr
      intro i j hi hj
      have q := congrFun (congrArg (fun M => M ⟨i,hi⟩) p) ⟨j,hj⟩
      change rectangle n m _ i j = C i j at q
      rwa [rectangle_in _ hi hj] at q
    _ = C := by
      change rectangle n m (rectangle n (2*x.1.2.1) (Rack.value x)) =
        rectangle n (2*x.1.2.1) (Rack.value x)
      funext i j
      by_cases a : i < n
      · by_cases b : j < 2*x.1.2.1
        · simp [rectangle,tab,a,b,show j<m by unfold m;omega]
        · simp [rectangle,tab,a,b]
      · simp [rectangle,tab,a]

namespace Loom
variable {T : I → ℝ}

def state (x : Loom F) := program x.tray
def baseInput (x : Loom F) := x.state.1
def start (x : Loom F) := x.state.2

theorem prepared (x : I → Loom F) (b : Budget T) (q : ∀ i,
    ((x i).r:ℝ) ≤ T i ∧ ((2*(x i).p:ℕ):ℝ) ≤ T i ∧ ((x i).r:ℝ)*(2*(x i).p:ℕ) ≤ T i) :
    Paid F x (fun i => Route.entry (x i).state) T := by
  have v := paid_array x b q
  have a := v.seq (paid_roster _ b (fun i => (q i).1)
    (fun i => (Nat.cast_le.mpr (show (x i).p ≤ 2*(x i).p by omega)).trans (q i).2.1))
  apply (v.pair (a.pair v.fst.snd.fst)).congr
  intro i
  unfold Route.entry Swap.data state
  rw [initial_coords _ (x i).sized]

end Loom

end

end NR53.Rack
