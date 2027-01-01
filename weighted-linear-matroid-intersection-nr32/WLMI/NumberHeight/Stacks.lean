import WLMI.Circuits.AuditMatrix
import WLMI.NumberHeight.Protection

/-! # Multiplying the square layers of a proposed certificate.
The candidate can be arbitrary, including one rejected later by the verifier. -/
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 4000
namespace WLMI.NumberHeight
open Height PivotBits Design WeightBits
open ThreadBits (Poly)
variable {K : Type} [Field K] [DecidableEq K] {g : Gauge K} {N a b i j k m : ℕ}
  {X Y Z : Ty} {s : Fin N → K} {w : Design.Name → ℕ} {h : 0 < N}
  {p : Expr X Y} {q : Expr Y Z}
open ColorHeight
set_option linter.unusedSectionVars false

namespace Square

abbrev Input := Ty.nat ⊗ₜ tableTy ⊗ₜ tableTy

def dim (N d : ℕ) := if 1 ≤ d then (if d ≤ N then d else N) else 1

theorem dim_pos (h : 0 < N) (d : ℕ) : 0 < dim N d := by
  unfold dim; split_ifs <;> omega

theorem dim_le (h : 0 < N) (d : ℕ) : dim N d ≤ N := by
  unfold dim; split_ifs <;> omega

theorem dim_eq (h : 0 < i) (e : i ≤ N) : dim N i = i := by
  unfold dim; split_ifs <;> omega

def result (h : 0 < N) (d : ℕ) (A B : Tab K N N) : Tab K N N :=
  fun i j => (Design.square (dim N d) h A * Design.square (dim N d) h B)
    (addr (dim_pos h d) i.val) (addr (dim_pos h d) j.val)

def Implements (e : Expr Input tableTy) :=
  ∀ {K : Type} [Field K] [DecidableEq K] {N : ℕ} (h : 0 < N)
    (s : Fin N → K) (w : Design.Name → ℕ) (d : ℕ) (A B : Tab K N N),
    e.eval h s w (d,A,B) = result h d A B

theorem from_square {A : Tab K N N} (p : Stored g N b tableTy A) (h : 0 < N) (d : ℕ) :
    Table g (Design.square d h A) b := by
  apply (joint_cells _).mp
  apply p.all.sub
  rintro _ ⟨u,v,rfl⟩
  exact ⟨addr h u.val,addr h v.val,rfl⟩

theorem to_square {d : ℕ} {A : Matrix (Fin d) (Fin d) K} (u : Table g A b)
    (e : 0 < d) : Stored g N b tableTy (fun i j => A (addr e i.val) (addr e j.val)) := by
  have v := (joint_cells A).mpr u
  constructor
  · intro i j
    exact Size.of_joint v ⟨addr e i.val,addr e j.val,rfl⟩
  · apply v.sub
    rintro x ⟨i,j,hx⟩
    exact ⟨addr e i.val,addr e j.val,Eq.symm hx⟩

theorem result_bound (h : 0 < N) (e : N ≤ i) (u : g.loss ≤ i)
    (d : ℕ) {A B : Tab K N N} (ha : Stored g N b tableTy A) (hb : Stored g N a tableTy B) :
    Stored g N (b+(a+i+i)) tableTy (result h d A B) := by
  have v := product (from_square ha h (dim N d)) (from_square hb h (dim N d))
  rw [Fintype.card_fin] at v
  exact (to_square v (dim_pos h d)).mono (by have := dim_le h d; omega)

variable {e : Expr Input tableTy} {d : Expr X .nat} {r : Expr X (.tab tableTy)}

def step (e : Expr Input tableTy) (d : Expr X .nat) (r : Expr X (.tab tableTy)) :
    Step X tableTy :=
  .seq (.pair (.seq (.atom .fst) d)
    (.pair (.seq (.atom .snd) (.atom .snd))
      (.read (.seq (.atom .fst) r) (.seq (.atom .snd) (.atom .fst))))) e

theorem control (ha : Controlled e) (hd : Controlled d) (hr : Controlled r) :
    Controlled (step e d r) :=
  .seq (.pair (.seq (.atom trivial) hd)
    (.pair (.seq (.atom trivial) (.atom trivial))
      (.read (.seq (.atom trivial) hr) (.seq (.atom trivial) (.atom trivial))))) ha

theorem step_eval (he : Implements e) (d : Expr X .nat) (r : Expr X (.tab tableTy))
    (h : 0 < N) (s : Fin N → K) (w : Design.Name → ℕ) (x : X.val K N) (t : ℕ)
    (y : Tab K N N) :
    (step e d r).eval h s w (x,t,y) =
    result h (d.eval h s w x) y (r.eval h s w x (addr h t)) :=
  he _ _ _ _ _ _

theorem linear (he : Implements e) (d : Expr X .nat) (hr : Tame r) :
    Linear (step e d r) := by
  obtain ⟨f,hf,uf⟩ := hr
  refine ⟨_,((cap_poly tableTy hf).add .id).add .id,?_⟩
  intro K _ _ g N i s w h u x hx t ht b y hy
  rw [step_eval he]
  have a := (uf h u x hx).2
  rw [Fits] at a
  exact result_bound h u.bound u.loss _ hy ((a _).store u)

end Square
end WLMI.NumberHeight
