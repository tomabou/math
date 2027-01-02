import NR15.Tier.SrGround

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Small.Screen
open NR53 Finset Matrix NR53.Skew NR53.Skew.Hubs NR53.Wedge
open NR53.Phys NR53.Front NR53.Front.Look NR53.Phys.Uncut
variable {F : Type} [Field F] [DecidableEq F] {n a m : ℕ}
  {I : Type*} {T : I → ℝ} {z y : Cabinet F} {f g : Grid F}
  {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)}
  {A C : Matrix (Fin n) (Fin n) F}
  {M : (Fin n → F) →ₗ[F] (Fin n → F)} {root : Fin n → Fin n}
  {w : Look R z P}
open NR53.Repair NR53.Repair.Actual
variable {c d : Command F} {u : Mem F} {x : Fin n → F} {k : ℕ}
variable {K L G : Matrix (Fin n) (Fin n) F} {price delay : Fin n → ℤ}
  {α t : ℤ} {color : Fin n → Bool} {W : (Fin n → F) →ₗ[F] (Fin n → F)}
  {s : Bundle F} {probe : ℕ → Fin n → F}
open NR53.Wedge.Spin NR53.Phys.Reader NR53.Branched NR53.Branched.Refill
variable {V X Y : Type} [Fintype V] [Fintype X] {pivot : Fin n}
  {times : V → ℤ} {arm : V → Fin n → F} {τ : Reprice.Task X n}
  {q r₀ : Fin n → Y} {π p : Fin n → ℤ} {κ : Replace.Packet F}
  {β : Spin.Structure (Fin n)} {labels : Mem ℕ} {fees : Mem ℤ}
variable {Q : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {H₀ : Form F (Fin n → F)} {g₀ : Fin n → Fin n} {G₀ : Fin n → FamilyOut F (Fin n)}
  {file : Refill.File F} {budget : ℕ}
variable {b : Started τ r₀ a pivot price delay K G arm W color κ π p labels fees u budget z}
  {N : (Fin n → F) →ₗ[F] (Fin n → F)}
open Archive
open NR53.Phys.Reader.Collect

structure Links (u v : Pile F) : Prop where
  height : u.2.1 = v.2.1
  pins : ∀ j < u.2.1, (u.2.2 j).2.1 = (v.2.2 j).2.1

namespace Links
variable {h h' : Pile F}

theorem top (w : Links h h') (p : 0 < h.2.1) : h.top.2.1 = h'.top.2.1 := by
  rw [Pile.top,Pile.top,← w.height]
  exact w.pins _ (Nat.sub_lt p Nat.one_pos)

theorem pop (w : Links h h') : Links h.pop h'.pop :=
  ⟨congrArg (· - 1) w.height,fun _ p => w.pins _ (lt_of_lt_of_le p (Nat.sub_le _ _))⟩

theorem streaks {h h' : Pile F} (w : Links h h') (i j : ℕ) : h.streaks i j = h'.streaks i j := by
  by_cases e : 0 < h.2.1
  · have t := w.top e
    rw [Pile.runs_pop e,Pile.runs_pop (h:=h') (by rw [← w.height];exact e),
      w.pop.streaks,Pile.starts,Pile.starts,w.height,t]
  rw [Pile.no_run (by omega : h.2.1 = 0),Pile.no_run (h:=h') (by rw [← w.height];omega)]
termination_by h.2.1
decreasing_by simp only [Pile.pop]; omega

theorem canonical (d : Front.Data F) (h : Pile F) : Links h (canon d h) := by
  refine ⟨rfl,?_⟩
  intro i v
  simp only [canon,tab_in _ _ v,fill]

open Bands
theorem tree {h h' : Fin n → Pile F} {j : Fin n} {r : Set (Fin n)}
    (t : Bands.Tree color h r j) (w : ∀ i ∈ r, Links (h i) (h' i)) :
    Bands.Tree color h' r j := by
  induction t generalizing h' with
  | flat m s v =>
    exact .flat m s (fun i t => (w i t).height.symm.trans (v i t))
  | @more h L j m s v a _ r ih =>
    have l (k) : childAt h' L k = childAt h L k := by
      ext i
      refine and_congr_right fun e => ?_
      rw [(w i e).top (v i e)]
    refine .more m s (fun i t => (v i t).trans_eq (w i t).height)
      (fun i t => by rw [← (w i t).top (v i t)];exact a i t) ?_ (fun k => by rw [l];exact r k)
    intro k y
    rw [l] at y ⊢
    exact ih k y (fun i t => (w i t.1).pop)

end Links

end NR15.Small.Screen

