import Rank2.OnlineMatrix.Scatter
import Rank2.Online.Access
import Rank2.UniformMM.Arrays
import Rank2.RightBasis.Collect

/-! Copy each cell through an individual read. Shape names are used in
both directions, including rectangular and empty tables. -/
set_option autoImplicit false
namespace Rank2.Online.Ordinal
open UniformMM RightBasis Run
variable {I J K : Type} [Address I] [Address J] {N : ℕ}

def rect (n m : ℕ) := 1+n+n*m

variable (u : Names I) (v : Names J)

def pull (u : Names I) (t : Store I K) : Run (Vector K u.n) :=
  collect fun i => tick (t.read (u.atPos i)) 8

def pack (x : Store I (Store J K)) : Run (Array2 K u.n v.n) :=
  collect fun i => (tick (x.read (u.atPos i)) 8).bind (pull v)

theorem pull_ok {t : Store I K} {f : I → K}
    (hd : t.tree.depth ≤ limit N) (h : ∀ i, (t.read i).val = f i) :
    Meets (pull u t) (Vector.ofFn fun i => f (u.atPos i)) (2+u.n*(rate N+8+5)) 0 := by
  apply collected
  intro i
  exact ⟨h _,Nat.add_le_add_right (rate_read _ _ hd) _,(t.read_cost _).2.le⟩

theorem pack_ok {x : Storage (Mat I J) K} {y : Mat I J K}
    (h : Rep N (Mat I J) x y) :
    let r := pack u v x
    graph r.val = (Matrix.of y).submatrix u.eqv v.eqv ∧
    r.work ≤ (4*rect u.n v.n)*rate N ∧ r.peak = 0 := by
  have hp : Meets (pack u v x)
      (Vector.ofFn fun i => Vector.ofFn fun j => y (u.atPos i) (v.atPos j))
      (2+u.n*((rate N+8)+(2+v.n*(rate N+8+5))+5)) 0 := by
    apply collected
    intro i
    have ht := h.2 (u.atPos i)
    exact Meets.bind
      (show Meets (tick (x.read _) 8) _ (rate N+8) 0 from
        ⟨rfl,Nat.add_le_add_right (rate_read _ _ h.1) _,(x.read_cost _).2.le⟩)
      (pull_ok v ht.1 (fun j => (ht.2 j).scalar))
  refine ⟨?_,hp.2.1.trans ?_,Nat.eq_zero_of_le_zero hp.2.2⟩
  · rw [hp.1]
    ext i j
    exact (congrArg (fun t : Vector K v.n => t.get j) (ofFn_at _ i)).trans (ofFn_at _ j)
  · have hr := rate_large N
    have hx := Nat.mul_le_mul_left v.n (show rate N+8+5 ≤ 4 * rate N by omega)
    have ht : rate N+8+(2+v.n*(rate N+8+5))+5 ≤ 4*rate N+4*(v.n*rate N) := by
      rw [Nat.mul_left_comm v.n] at hx
      omega
    exact (Nat.add_le_add (show 2 ≤ 4*rate N by omega) (Nat.mul_le_mul_left _ ht)).trans
      (by unfold rect;exact le_of_eq (by ring))

def push (u : Names I) (r : Vector K u.n) : Run (Store I K) :=
  u.scatter fun i => .step (r.get i) 8

def unpack (a : Array2 K u.n v.n) : Run (Store I (Store J K)) :=
  u.scatter fun i => tick (push v (a.get i)) 8

theorem push_ok (r : Vector K u.n) (hu : u.n ≤ N) :
    Rep (K:=K) N (Table I Scalar) (push u r).val (fun i => r.get (u.eqv.symm i)) ∧
      (push u r).work ≤ 8*u.n+(1+u.n)*rate N ∧ (push u r).peak = 0 := by
  rw [Nat.mul_comm 8]
  exact ⟨⟨(u.scatter_depth _).trans (limit_mono hu),
    fun i => u.scatter_inv _ i⟩,u.scatter_work _ hu (fun _ => le_rfl),
    u.scatter_peak _ (fun _ => rfl)⟩

theorem unpack_ok (a : Array2 K u.n v.n) (hu : u.n ≤ N) (hv : v.n ≤ N) :
    let r := unpack u v a
    Rep (K:=K) N (Mat I J) r.val ((graph a).submatrix u.eqv.symm v.eqv.symm) ∧
    r.work ≤ (4*rect u.n v.n)*rate N ∧ r.peak = 0 := by
  refine ⟨⟨(u.scatter_depth _).trans (limit_mono hu),fun i => ?_⟩,?_,
    u.scatter_peak _ (fun i => (push_ok v (a.get i) hv).2.2)⟩
  · dsimp only [unpack]
    rw [u.scatter_inv]
    exact (push_ok v (a.get (u.eqv.symm i)) hv).1
  · apply (u.scatter_work _ hu
      (fun i => Nat.add_le_add_right (push_ok v (a.get i) hv).2.1 8)).trans
    have hr := rate_large N
    have hx := Nat.mul_le_mul_right v.n (show 8 ≤ rate N by omega)
    have ht : 8*v.n+(1+v.n)*rate N+8 ≤ 2*rate N+2*(v.n*rate N) := by
      rw [Nat.add_mul,Nat.one_mul]
      rw [Nat.mul_comm (rate N)] at hx
      omega
    apply (Nat.add_le_add_right (Nat.mul_le_mul_left _ ht) _).trans
    unfold rect
    exact le_of_eq_of_le (by ring : _ = rate N + 3*(u.n*rate N)+2*(u.n*v.n*rate N))
      (by rw [show 4*(1+u.n+u.n*v.n)*rate N =
        4*rate N + 4*(u.n*rate N)+4*(u.n*v.n*rate N) by ring];omega)

end Rank2.Online.Ordinal

