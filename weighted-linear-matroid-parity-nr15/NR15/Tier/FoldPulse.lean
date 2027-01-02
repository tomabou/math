import NR15.Tier.FoldTone
/-! Sweep the restored cabinet by physical depth in the proof.
Within a cell the inverse operation is a rank-two update. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Fold
open NR53 NR53.Packing NR53.Phys NR53.Phys.Bands NR53.Front Finset NR15.Run
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n d f k l m b : ℕ}
  {x : Cabinet F} {i j a : Fin n}

variable {q r s : Slot x} {p : Level.Sound n x}

open Matrix NR53.Skew NR53.Skew.Hubs NR53.Phys.Drain NR53.Wedge
open NR15.Flag.Ordered (Slice)
namespace Wave
variable {U H : Type} {D : Skew.Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {h : Fin n → Pile F}
  {A B C : Square F n} {π : Fin n → ℤ}
  {G L : Type} [DecidableEq L] {τ : Reprice.Task G n}
  {f₀ : L → G} {pay : L → ℤ} {T : Set H}
  {M : (Fin n → F) →ₗ[F] (Fin n → F)} {ρ : Fin n → Fin n}

def pulse (x : Cabinet F) (d : ℕ) (B : Square F n) : Square F n :=
  Matrix.of fun i j =>
    let h := Level.head x i d
    B i j + Slice.scalar x d i.val * B h j - Slice.scalar x d j.val * B h i

def trace (x : Cabinet F) (C : Square F n) := NR53.scan C (pulse x)

theorem forward (x : Cabinet F) (C : Square F n) (d : ℕ) (i j : Fin n) :
    trace x C (d+1) i j = trace x C d i j +
      Slice.scalar x d i.val * trace x C d (Level.head x i d) j -
      Slice.scalar x d j.val * trace x C d (Level.head x i d) i := rfl

theorem diagonal (a : ∀ i, C i i = 0) (x : Cabinet F) (d : ℕ) (i : Fin n) :
    trace x C d i i = 0 := by
  induction d with
  | zero => exact a i
  | succ d h => rw [forward,h,zero_add,sub_self]

def Near (x : Cabinet F) (d : ℕ) (i j : Fin n) :=
  d ≤ Level.depth x i.val ∧ d ≤ Level.depth x j.val ∧ Level.label x i.val d = Level.label x j.val d

def Both (x : Cabinet F) (d : ℕ) (i j : Fin n) :=
  d < Level.depth x i.val ∧ d < Level.depth x j.val ∧ Level.label x i.val d = Level.label x j.val d

def Apart (x : Cabinet F) (d : ℕ) (i j : Fin n) :=
  Both x d i j ∧ Level.label x i.val (d+1) ≠ Level.label x j.val (d+1)

theorem Both.near (m : Both x d i j) : Near x d i j := ⟨m.1.le,m.2.1.le,m.2.2⟩

theorem near_iff (p : Level.Sound n x) : Near x d i j ↔ Level.common x i j d := by
  rw [← Level.together p.own p.order]
  simp [Near,Level.apart,and_assoc]

theorem back (p : Level.Sound n x) (a : Near x (d+1) i j) : Both x d i j :=
  ⟨a.1,a.2.1,((near_iff p).mpr (Level.back p.own p.order ((near_iff p).mp a))).2.2⟩

theorem Near.pivot (p : Level.Sound n x) (a : Near x d i j) :
    Near x d (Level.head x i d) j := by
  have u := Level.location p a.1
  have m := ((Level.layers p.own p.order _).tree _ ⟨_,u⟩).here
  exact ⟨m.1,a.2.1,m.2.trans (u.2.symm.trans a.2.2)⟩

theorem Near.same (v : Slice x d R π h) (a : Near x d i j) : Wedge.home R i = Wedge.home R j :=
  Fin.ext ((v.pin _ a.1).symm.trans (a.2.2.trans (v.pin _ a.2.1)))

theorem identity (p : Level.Sound n x) (v : Slice x d R π h) (u : d ≤ Level.depth x i.val) :
    Level.head x i d = Wedge.home R i :=
  Fin.ext ((Level.head_eq p u).trans (v.pin _ u))

variable (y : Drain.Data B τ f₀ pay R π (Front.paint n x.1.1) h P T)
    (v : Slice x d R π h) (z : Layer R π (Front.paint n x.1.1) h P)

include y v in
theorem lift (p : Level.Sound n x)
    (u : ∀ i j, Near x d i j → trace x C d i j = shade x A i j)
    (b : Both x d i j) :
    trace x C (d+1) i j = shade x (Uncut.change A z.L) i j := by
  rw [forward,sweep z A i j (b.near.same v).symm,v.coeff y z b.1,v.coeff y z b.2.1,
    u _ _ b.near,u _ _ (b.near.pivot p),
    u _ _ (Near.pivot p ⟨b.1.le,b.1.le,rfl⟩),identity p v b.1.le]

end Wave
end NR15.Tier.Fold
