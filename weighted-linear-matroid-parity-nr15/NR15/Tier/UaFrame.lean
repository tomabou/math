import NR15.Tier.UaGrant
import NR15.Tier.TpStable
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Small.Screen.Glaze
open NR15.Chamber
open NR53 Front Phys Wedge Wedge.Spin Matrix Finset Classical
open NR53.Phys.Reader NR53.Phys.Reader.Collect
open NR53.Repair NR53.Repair.Actual
variable {F : Type} [Field F] {n a : ℕ} [DecidableEq F]
  {i j : Fin n} {k q : ℕ} {u v : Pile F} {z y : Cabinet F}
  {h : Fin n → Pile F} {p π s : Fin n → ℤ} {P : FamilyOut F (Fin n)}
  {d : Plate F n} {L : Set (Fin n)}
set_option maxHeartbeats 850000

open Branched Branched.Refill
def Sized (n a : ℕ) (u : Pile F) := ∀ j < u.2.1, (u.2.2 j).2.2.2.1.1 = (n,a)

theorem Sized.add (h : Sized n a u) (d : Front.Data F) (b : d.1 = (n,a))
    (m k : ℕ) (c : F) (i : ℕ) : Sized n a (u.add m k c d i) := by
  intro j w
  change j < u.2.1+1 at w
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ w) with rfl | e
  · simp [Pile.add,store,b]
  simp [Pile.add,store,e.ne,h j e]

theorem Sized.pop (h : Sized n a u) : Sized n a u.pop :=
  fun _ m => h _ (lt_of_lt_of_le m (Nat.sub_le _ _))

theorem Sized.resize (h : Sized n a u) (k : ℕ) : Sized n a (u.resize k) := h

theorem dimensions (x : Refill.File F) (i k : ℕ) :
    Sized x.width x.rows (x.cell i k).2.2 := by
  induction k with
  | zero => exact fun j w => (Nat.not_lt_zero j w).elim
  | succ k ih =>
    change Sized x.width x.rows (x.write i k (x.cell i k)).2.2
    simp only [Refill.File.write]
    split
    · exact ih.add _ rfl _ _ _ _
    exact ih

theorem sized (x : Refill.File F) : ∀ i < x.width, Sized x.width x.rows (x.towers i) := by
  intro i h
  rw [Refill.File.towers,tab_in _ _ h,Refill.File.line,tab_in _ _ h]
  exact dimensions _ _ _

open Skew Skew.Hubs Front.Look
open Stages
variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P₁ : H → FamilyOut F (Fin n)}

theorem stored (w : Look R z P₁) (i : Fin n) (r : Sized n a (piles n z i))
    (t : z.1.1.1.1.1 = (n,a)) : Sized n a (w.stored i) := by
  rw [Look.stored,Save.record]
  split
  · exact r.resize _
  rw [Save.update]
  split
  · exact r.add _ t _ _ _ _
  split
  · exact r.resize _
  exact r

theorem next (w : Look R z P₁) (r : Uniform n a z)
    (t : z.1.1.1.1.1 = (n,a)) : Uniform n a (hopBack z) := by
  constructor
  · intro j e
    let i : Fin n := ⟨j,e⟩
    have q := stored w i (r.1 j e) t
    change Sized n a (piles n (hopBack z) i)
    rw [show piles n (hopBack z) i = w.peel.pile i from w.registered.pop i,Peel.pile]
    split
    · exact q.pop
    exact q
  intro i b
  rw [Desk.emptied w.state i b]
  exact ⟨rfl,rfl⟩

theorem walk (m : Walk R z P₁ y)
    (r : Uniform n a z) (t : z.1.1.1.1.1 = (n,a)) : Uniform n a y := by
  induction m with
  | stop => exact r
  | step w _ ih => exact ih (next w r t) t

end NR15.Small.Screen.Glaze
