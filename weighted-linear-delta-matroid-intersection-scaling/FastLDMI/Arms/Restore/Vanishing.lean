import FastLDMI.Arms.Restore.Transfer

/-! # Vanishing on the earlier flag forces every new active part to be removable -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.Restore
open Polar

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h : V → V} {B C : Matrix V V K} {D s t u q : Finset V}
    {X Y : Site V K} {J : Set (V → K)} {P L : List (Site V K)}
    {f g r x y z a b w : V → K}

open TF

def Blocked (h : V → V) (B : Matrix V V K) (D : Finset V)
    (X : Site V K) (s : Finset V) (r : V → K) :=
  ∀ q, Packet h (X.zone \ D) q → ¬KernelTest B (s ∪ q) X.normal r

theorem blocked_of_flag {n : ℕ} {F : Book V K n} {i : Fin n}
    (p : Stage h B D J X s f) (o : F.Rule h B X)
    (k : F.pick i = s) (e : F.before r i) :
    Blocked h B D X s r := by
  subst s
  intro q m y
  have v := o.pick i
  have z : Packet h X.zone (F.pick i ∪ q) := ⟨union_subset v.sub (m.sub.trans sdiff_subset),
    v.whole.join m.whole,v.nonempty.mono subset_union_left⟩
  have j : F.pick i ⊂ F.pick i ∪ q := by
    obtain ⟨a,l⟩ := m.nonempty
    exact ⟨subset_union_left,fun h => (mem_sdiff.mp (m.sub l)).2 (p.sub (h (mem_union_right _ l)))⟩
  exact ((z.broken p.clean).signal _ _).mp y (o.strict e z j)

theorem Stage.vanish (p : Stage h B D J X s f)
    (o : Projection B C D J) (u : Used h B X s) (e : f = wire B X s)
    (n : Away s g) (b : Blocked h B D X s g)
    (w : ∀ i ∈ X.zone \ D, g i = r i) :
    ¬hit h C (X.zone \ D) f r := by
  intro z
  have m : hit h C (X.zone \ D) f g :=
    hit_congr z (fun _ _ _ _ => rfl) (fun i y => ⟨rfl,(w i y).symm⟩)
  obtain ⟨q,j,k,l⟩ := m
  exact b _ ⟨j,k,nonempty_of_test l⟩ (p.transfer o u e
    ⟨j,k,nonempty_of_test l⟩ n l)

variable {I : Type} {M : I → Site V K} {L : Finset I} {i : I}

structure Reentry (h : V → V) (B C : Matrix V V K) (D : Finset V) (J : Set (V → K))
    (X : Site V K) (s : Finset V) (f : V → K)
    (M : I → Site V K) (L : Finset I) : Prop where
  stage : Stage h B D J X s f
  used : Used h B X s
  exact : f = wire B X s
  survey : Survey h C (X.zone \ D) f M L

namespace Reentry

theorem vanish (p : Reentry h B C D J X s f M L)
    (o : Projection B C D J) (n : Away s g) (b : Blocked h B D X s g)
    (w : ∀ i ∈ X.zone \ D, g i = r i) (k : i ∈ L) :
    (M i).off r := by
  by_contra v
  exact p.stage.vanish o p.used p.exact n b w ((p.survey.exact r).mpr ⟨_,k,v⟩)

theorem inner (p : Reentry h B C D J X s f M L) (k : i ∈ L)
    (y : (M i).inside x) : Rest X D s f x :=
  p.used.rest p.stage.clean (y.1.mono (p.survey.sub _ k)) ((p.survey.source _ k).silent y)

theorem outer (p : Reentry h B C D J X s f M L) {j : V} (k : j ∈ X.zone \ D)
    (z : dark M L j) : Rest X D s f (Star.unitVec K j) := by
  apply p.used.rest p.stage.clean
  · intro i n
    have h : i ≠ j := fun e => n (e.symm ▸ k)
    simp [h]
  rw [Star.dot_unit]; exact p.survey.off j k z

end Reentry
end FastLDMI.Arms.Restore
