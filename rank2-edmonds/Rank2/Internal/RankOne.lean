import Rank2.Internal.Level
import Rank2.Internal.Feedback

/-! Local rank-one interfaces, after source and sink feedback.
Resolvent identities can always be used with the original full
array dimensions because a restricted scale annihilates rows and
columns outside its support. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Cut
open Pencil Transfer
open Forest (mask mask_mul mul_mask)
open scoped Matrix
variable {K L : Type} [Field K] [Field L] {m : ℕ} {C S T : Mid m K}
    {a f r : Left m K} {b c g : Right m K} {s t : Support m}
    {x : Fin m → K} {i j : Fin m}

def Cross (C : Mid m K) (c : Right m K) (r : Left m K) (s t : Support m) :=
  ∀ i j, s i = true → t j = true → block C i j = col c i * row r j

theorem Cross.map (hc : Cross C c r s t) (e : K →+* L) :
    Cross (C.map e) (c.map e) (r.map e) s t := by
  intro i j hi hj
  rw [block_map,col_map,row_map,← Matrix.map_mul,hc _ _ hi hj]

theorem Cross.masked (h : Cross C c r s t) :
    mask s K * C * mask t K = mask s K * c * r * mask t K := by
  ext i j
  rw [mul_mask,mul_mask,mask_mul,Matrix.mul_assoc,mask_mul]
  cases hi : s i.1 <;> cases hj : t j.1 <;> simp only [ite_true, Bool.false_eq_true,ite_false]
  have he := congrFun (congrFun (h i.1 j.1 hi hj) i.2) j.2
  simpa only [Matrix.mul_apply,block_apply,col_apply,row_apply] using he

theorem mask_port (hi : s i = true) : mask s K * port i = port i := by
  ext p q
  rw [mask_mul]
  cases hp : s p.1
  · have hn : p ≠ (i,q) := by intro e; subst p; simp [hi] at hp
    simp [port,hn]
  · rfl

theorem port_mask (hi : s i = true) : (port i)ᵀ * mask s K = (port i)ᵀ := by
  ext p q
  rw [mul_mask]
  cases hq : s q.1
  · have hn : q ≠ (i,p) := by intro e; subst q; simp [hi] at hq
    simp [port,hn]
  · rfl

theorem Cross.apply {I J : Type} (h : Cross C c r s t) {M : Matrix I (Line m) K}
    {N : Matrix (Line m) J K} (hs : M * mask s K = M) (ht : mask t K * N = N) :
    M * C * N = M * c * r * N := by
  have he := congrArg (fun A => M * A * N) h.masked
  simp only [← Matrix.mul_assoc,hs] at he
  simpa only [Matrix.mul_assoc,ht] using he

theorem Cross.left (h : Cross C c r s t) (hj : t j = true)
    (hr : Resolves C (scales x) S) (hx : Supported s x) (a : Left m K) :
    row (moveL C S a) j = row a j + (a*S*c) * row r j := by
  rw [row_eq,moveL,Matrix.add_mul,h.apply (by rw [Matrix.mul_assoc,solve_mask hr hx])
    (mask_port hj),row_eq,row_eq,← Matrix.mul_assoc]

theorem Cross.right (h : Cross C c r s t) (hi : s i = true)
    (hr : Resolves C (scales x) S) (hx : Supported t x) (b : Right m K) :
    col (moveR C S b) i = col b i + col c i * (r*S*b) := by
  rw [col_eq,moveR,Matrix.mul_add,col_eq,col_eq]
  simp only [← Matrix.mul_assoc,h.apply (port_mask hi) (mask_solve hr hx)]

theorem Cross.block (h : Cross C c r s t) (h' : Cross C g f t s) (hi : s i = true)
    (hr : Resolves C (scales x) S) (hx : Supported t x) :
    Internal.block (advance C S) i i =
      Internal.block C i i + col c i * (r*S*g) * row f i := by
  rw [block_eq,advance,Matrix.mul_add,Matrix.add_mul,block_eq,col_eq,row_eq]
  simp only [← Matrix.mul_assoc,h.apply (port_mask hi) (mask_solve hr hx)]
  have he := h'.apply (solve_mask hr hx) (mask_port hi)
  have hh := congrArg (fun U => (port i)ᵀ * c * r * U) he
  simp only [← Matrix.mul_assoc] at hh
  rw [hh]

end Rank2.Internal.Cut

