import NR53.SteerCost

/-! Pulling back the raw physical table along the computed directions.
A corrected contact costs at most four old entries. -/
set_option autoImplicit false
namespace NR53.Front
open Finset Matrix Skew Skew.Hubs
variable {F U H : Type} [Field F] [DecidableEq F] [Fintype U] {n : ℕ}
  {D : Family F (Fin n) U} {R : Hubs D H} {E : R.Resolution}
  {x : Data F} {a : Desk F} {s : State F H (Fin n)} {i j : Fin n}

def arrow (z : MapData F) (j : ℕ) := (j,markAt z j,factorAt z j)
def bend (x : Data F) (z : MapData F) (i j : ℕ) :=
  row x (arrow z j) i - factorAt z i * row x (arrow z j) (markAt z i)
def raySource (x : Data F) (z : MapData F) (i : ℕ) :=
  x.2.2.2 i - factorAt z i * x.2.2.2 (markAt z i)

variable {z : MapData F} {g : Guide E}
  {B : Matrix (Fin n) (Fin n) F} {c : Fin n → F}

omit [DecidableEq F] in
theorem Shows.proj (a : Shows z g) (v : Fin n → F) (i : Fin n) :
    v ⬝ᵥ g.vec i = v i - factorAt z i * v (g.point i) := by
  rw [Guide.vec,dotProduct_sub,dotProduct_smul,dot_axis,dot_axis,smul_eq_mul,a.value]

omit [DecidableEq F] in
theorem Shows.pulled (a : Shows z g) (d : ∀ i j : Fin n, edge x i.val j.val = B i j)
    (i j : Fin n) : bend x z i j = g.vec i ⬝ᵥ B *ᵥ g.vec j := by
  have u (k : Fin n) : row x (arrow z j) k = (B *ᵥ g.vec j) k := by
    change _ = B k ⬝ᵥ g.vec j
    rw [a.proj,row,arrow]
    simp only [a.pin,d]
  rw [dotProduct_comm,a.proj,bend,a.pin,u,u]

omit [DecidableEq F] in
theorem Shows.source (a : Shows z g) (d : ∀ i : Fin n, x.2.2.2 i.val = c i)
    (i : Fin n) : raySource x z i = c ⬝ᵥ g.vec i := by
  rw [a.proj,raySource,a.pin,d,d]

variable {X : Type} {f : X → Data F} {r : X → MapData F} {b e : X → ℕ}

theorem bend_cost (v : Fixed F f) (y : Fixed F r) (w : Fixed F b) (q : Fixed F e) :
    Fixed F (fun i => bend (f i) (r i) (b i) (e i)) := by
  have t := q.pair ((mark_cost y q).pair (factor_cost y q))
  exact (row_cost v t w).sub ((factor_cost y w).mul (row_cost v t (mark_cost y w)))

theorem ray_cost (v : Fixed F f) (y : Fixed F r) (w : Fixed F b) :
    Fixed F (fun i => raySource (f i) (r i) (b i)) :=
  (v.snd.snd.snd.get w).sub ((factor_cost y w).mul (v.snd.snd.snd.get (mark_cost y w)))

end NR53.Front
