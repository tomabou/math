import FastLDMI.Arms.Restore.Provenance
import FastLDMI.Arms.Restore.Vanishing

/-! # The post-pivot tests used for restarting residual blocks -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.Restore
open Polar

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h : V → V} {B C : Matrix V V K} {D s t u q : Finset V}
    {X Y : Site V K} {J : Set (V → K)} {P L : List (Site V K)}
    {f g r x y z a b w : V → K}


variable {I : Type} [DecidableEq I] {S F U : Finset V}
    {A : I → Site V K} {T M : Finset I} {i j : I} {l : V}

open TF

def restore (C : Matrix V V K) (D : Finset V) (l : V) (i : V) :=
  if i ∈ D then 0 else C l i

-- Sign chosen so that the form is evaluated with y in the row slot.
def contact (B : Matrix V V K) (y : V → K) := -(B *ᵥ y)

def partialRow (B : Matrix V V K) (X : Site V K) (y : V → K) :=
  contact B (y - piece X.zone y)

omit [Fintype V] in
theorem restore_away (C : Matrix V V K) (D : Finset V) (l : V) :
    Away D (restore C D l) := fun _ h => if_pos h

omit [Fintype V] in
theorem restore_off {i' : V} (n : l ∉ D) : restore C D i' l = C i' l := if_neg n

theorem from_pivot (b : Alt B) (c : Alt C) (e : ∀ j ∈ J, Supp D j)
    {G : Mat V K} (g : Alt G) (p : Pivot B D G)
    (d : ∀ i ∉ D, ∀ j ∉ D, G i j = C i j) : Projection B C D J := by
  refine ⟨b,c,e,fun x w => ⟨swapOn D x (mv G x),?_,?_,?_⟩⟩
  · intro i m; simp [swapOn,m]
  · intro i m
    change mv B _ _ = _
    rw [p.symm b g,swapOn,if_pos m,w _ m]
  intro i m
  change mv B _ _ = mv C _ _
  rw [p.symm b g,swapOn,if_neg m]
  apply mv_congr (s := univ \ D) _ _
  · intro j n;exact w _ (by simpa using n)
  exact fun _ h => d i m _ (mem_sdiff.mp h).2

omit [DecidableEq I] in
theorem contact_restore (o : Projection B C D J)
    (v : Projected B C D (Star.unitVec K l) y) : contact B y = restore C D l := by
  ext i
  by_cases n : i ∈ D
  · simp [contact,v.killed i n,restore,n]
  rw [contact,Pi.neg_apply,v.result i n,restore_off n]
  change -(C i ⬝ᵥ Star.unitVec K l) = _
  rw [Star.dot_unit,o.after.skew,neg_neg]

theorem Stage.erase (p : Stage h B D J X s f)
    (v : Projected B C D (Star.unitVec K l) y) (w : l ∉ X.zone) :
    Supp s (piece X.zone y) := by
  intro i n
  by_cases b : i ∈ X.zone
  · have a : i ∉ D := fun c => n (p.overlap.symm ▸ mem_inter.mpr ⟨b,c⟩)
    have t : i ≠ l := fun e => w (e ▸ b)
    simpa [piece,b,t] using v.change i a
  exact piece_zero b

theorem Stage.blocked (p : Stage h B D J X s f)
    (o : Projection B C D J) (v : Projected B C D (Star.unitVec K l) y)
    (w : l ∉ X.zone)
    {n : ℕ} {G : Book V K n} {i : Fin n}
    (k : G.Rule h B X) (m : G.pick i = s) (e : G.before (partialRow B X y) i) :
    Blocked h B D X s (restore C D l) := by
  intro q a h
  have g := (k.pick i)
  rw [m] at g
  have z : Packet _ X.zone (s ∪ q) := ⟨union_subset g.sub (a.sub.trans sdiff_subset),
    g.whole.join a.whole,g.nonempty.mono subset_union_left⟩
  have j := z.broken p.clean
  have b := blocked_of_flag p k m e _ a
  rw [j.signal] at b h
  apply h
  rw [← contact_restore o v]
  have d := zero_dot ((p.erase v w).mono subset_union_left)
    (show Away (s ∪ q) (B *ᵥ echo B (s ∪ q) X.normal) from (j.flat _).1.2)
  have u : B *ᵥ piece X.zone y ⬝ᵥ echo B (s ∪ q) X.normal = 0 := by
    rw [dotProduct_comm,Star.alternate o.before,d,neg_zero]
  rw [partialRow,contact,mulVec_sub,neg_dotProduct,sub_dotProduct,u,sub_zero] at b
  rw [contact,neg_dotProduct]
  exact not_not.mp b

end FastLDMI.Arms.Restore
