import Rank2.Internal.PeelCover
import Rank2.Retain.Rank
/-! Complete the independent equations by pinning the surviving roots.
A supported permutation exists for purely combinatorial reasons. The
determinant is used to prove existence and is never evaluated. -/


set_option autoImplicit false
noncomputable section
namespace Rank2.Local
open Matrix Transfer Pencil Reach Run Polynomial
open Internal (Supported Mid)
variable {m d w : ℕ} {K I J : Type} [Field K]
variable {F : Type} [Field F] {A : Matrix I (Line m) K} {B : Mid m K} {D : Matrix (Line m) J K}
    {x y : Fin m → K} {P Q S U : Finset (Fin m)} {i j : Fin m}
    {v u a b : Line m → K} {e r : Line m} {c : K} {n k p q : ℕ}
local notation "T" => Line m

open History
variable {α β γ : Fin 2} {g : Gauge K} {h h' : ℕ} {l l' : Log m K} {H : Flat m K}
  {C : Route m} {t : Eqn m K} {o : Policy m} {U₀ : Cover m}

namespace Chase
open Finset
open scoped Classical
variable {σ : Equiv.Perm (Line m)} {u₀ : Cover m}


def pins (l : Log m K) : Mid m K :=
  of fun e => match l.recs e with
  | none => Pi.single e 1
  | some o => normal o (l.raw e)

theorem pinned (he : l.recs e = none) (v : T → K) : (pins l *ᵥ v) e = v e := by
  simp [pins,mulVec,he,dotProduct,Pi.single_apply,ite_mul]

theorem violation (he : l.recs e = some o) (v : T → K) :
    (pins l *ᵥ v) e = 0 ↔ (o.ends.eqn (l.raw e)).Holds v := by
  change (pins l *ᵥ v) e = 0 ↔ v o.ends.l = l.raw e * v o.ends.r
  simp only [pins,mulVec,of_apply,he,dotProduct,normal,sub_mul,sum_sub_distrib,
    ite_mul,zero_mul,one_mul]
  simp [sub_eq_zero]

theorem unique (hl : l.Sound g h) (hx : pins l *ᵥ v = 0) : v = 0 := by
  have hv : l.flat.In v := (hl.rep _).mpr
    (fun _ _ he => (violation he v).mp (congrFun hx _))
  funext e
  rw [hv e]
  by_cases he : e ∈ l.flat.live
  · have hn := pinned ((hl.slots _).mpr (hl.valid.anchor he)) v
    rw [←hn,hx,Pi.zero_apply,mul_zero,Pi.zero_apply]
  rw [hl.valid.dead he,zero_mul,Pi.zero_apply]

theorem invertible (hl : l.Sound g h) : IsUnit (pins l) := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro x y he
  exact sub_eq_zero.mp (unique hl (by rw [mulVec_sub,he,sub_self]))

def Assignment (u : Cover m) (σ : Equiv.Perm T) :=
  ∀ i : T, match u.recs (σ i) with
  | none => i = σ i
  | some o => i = o.ends.l ∨ i = o.ends.r ∧ o.ends.link = true

theorem assignable (hl : l.Sound g h) : ∃ σ, Assignment l.page σ := by
  have hd := ((Matrix.isUnit_iff_isUnit_det _).mp (invertible hl)).ne_zero
  rw [Matrix.det_apply'] at hd
  obtain ⟨σ,_,hs⟩ := exists_ne_zero_of_sum_ne_zero hd
  refine ⟨σ,fun i => ?_⟩
  have hi := prod_ne_zero_iff.mp (mul_ne_zero_iff.mp hs).2 i (mem_univ i)
  simp only [Book.page,pins,of_apply] at hi ⊢
  cases he : l.recs (σ i) with
  | none => by_contra hn; simp [he,Pi.single_eq_of_ne hn] at hi
  | some o =>
    by_cases h : i = o.ends.l
    · exact Or.inl h
    right
    simp only [he,normal,h,ite_false] at hi
    by_cases hr : i = o.ends.r
    · exact ⟨hr,(hl.link _ _ he).mpr (by simpa [hr] using hi)⟩
    simp [hr] at hi

def pick (u : Cover m) : Equiv.Perm T :=
  Paid.allocate u

theorem picked (hl : l.Sound g h) : Assignment l.page (pick l.page) := by
  obtain ⟨σ,hσ⟩ := assignable hl
  exact Paid.allocated (Paid.possible (u:=l.page) (σ:=σ) hσ)

end Chase
end Rank2.Local
