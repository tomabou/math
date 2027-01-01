import FastLDMI.External.Route
import FastLDMI.Small.Internal

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.External
open Arbor Polar Isle Unroll Small Shear Batched Pulse Small.Code
noncomputable section
variable {V K W U : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
  [Fintype W] [DecidableEq W] [Fintype U] [DecidableEq U]
  {C D : Finset V} {P Q : Input V K} {h i j : V} {L M N : Matrix V V K}
  {x y : Store V K} {z : Answer V K} {r s : List (Event V K)}
  {t n B c k β : ℕ} {e : U → V} {φ : Finset V → Bool} {m : V → V}
  {A : Matrix V W K} {E F H : Matrix W V K} {b : Bool}
  {v : Axis V} {w : Axis W} {G : MM.Kernels} {p : Packet V W K}
  {o : W → V → Pulse K}

/-- Local update including all external rows. -/
def patch (G : MM.Kernels) (c : ℕ) : Patch V W K :=
  fun v w C h x D m old new o => do
    let z ← solve v C h x D m old new
    let E ← slab w v univ C o
    let F ← route G v w C D c m x z E
    let y ← ref z.out
    Pulse.join y F

def fee (c β : ℕ) := 21000000*(c+1)*β

theorem bound (u : Rate v w G K C D n β) (c : ℕ) :
    20000000*(c+1)*(n*C.card+C.card^3)*D.card+1+
    (1500*unit c β n C D+1+(253000*unit c β n C D+1+6)) ≤
    fee c β*(n*C.card+C.card^3)*D.card := by
  let J := (c+1)*β*(n*C.card+C.card^3)*D.card
  have m := Nat.mul_le_mul_right D.card (Nat.mul_le_mul_right (n*C.card+C.card^3)
    (Nat.le_mul_of_pos_right (c+1) u.fuel.pos))
  have b : unit c β n C D ≤ J := by
    unfold J unit
    rw [mul_assoc ((c+1)*β) n]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_add_right ..))
  have a := u.pos c
  rw [show 20000000*(c+1)*(n*C.card+C.card^3)*D.card =
    20000000*((c+1)*(n*C.card+C.card^3)*D.card) by ring,
    show fee c β*(n*C.card+C.card^3)*D.card = 21000000*J by unfold fee J;ring]
  change _ ≤ J at m
  omega

theorem service (f : Fuel G K n β) (t c : ℕ) :
    Service n t c (fee c β) (patch G c : Patch V W K) := by
  constructor
  intro v w C D h x P Q L E o a b j p g
  have u : Rate v w G K C D n β :=
    ⟨⟨a,b,(Nat.pow_le_pow_left p.bound.le 2).trans j,p.subset,p.nonempty⟩,f⟩
  unfold patch
  apply Ensures.mono _ (bound u c)
  apply (Small.internal v p a j).then_do
  intro z d
  apply (data u c g).then_do
  intro A l
  apply (route_ok u p d A).then_do
  intro F r
  apply local_read (m:=4)
  obtain ⟨M,q,_⟩ := d
  refine ⟨⟨q.normal,M,?_⟩,le_rfl⟩
  intro U _ _ e s
  refine ⟨⟨p.forest,q.forest,q.above s⟩,?_⟩
  change F.submatrix id e = E.submatrix id e * _
  rw [input l r s,q.rotated s]

theorem available {ε S T B H : ℝ} (g : MM.Realizes G ε S T B H) (a : 1 ≤ β)
    (b : S*(n:ℝ)^ε ≤ β) (j : T*(n:ℝ)^ε ≤ β) (t c : ℕ) :
    Service n t c (fee c β) (patch G c : Patch V W K) :=
  service (Batched.kernels g a b j K) t c


end
end FastLDMI.External
