import FastLDMI.Tier.Traverse.Open

/-! # Preserving the open partition and its two accounts -/

open Matrix Finset LDMI
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Traverse
open Polar Arbor Unroll Inventory Pulse
noncomputable section
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K]
  {P P₀ : Book V K} {M N A : Polar.Change V K} {Y Z : Bin V K}
  {i j h : V} {l : ℤ} {f : V → K} {B : Bed V K} {c : V → Twig V K}
  {a b p q : ℕ}

variable {x y : State V K} {t : Policy} {z : View V K}
  {r : Axis V} {D : Disk V K} {v : Batch.Frame V K} {s : Entry V K}

namespace Opened
variable (w : Opened t x a b h l z)
include w

theorem recover_low {P : Book V K} {N : Polar.Change V K}
    (g : Cache P z.inner (x.part h) z.below N) (u : x.m i = h) :
    let y := descend x h l z
    Stored P y.bank (y.part (y.m i)) (y.m i) y.q N (y.nodes (y.m i)) := by
  dsimp only
  have s := w.inside u
  have y : (descend x h l z).nodes (z.below.m i) = z.below.nodes (z.below.m i) :=
    if_pos (w.sub u)
  rw [s,new_m u,y]
  exact ((restored x h z.inner).sub (D := region (x.part h) z.below.m (z.below.m i))
    (fun _ r => r.1)).stored ((g.stored i u).congr rfl
      ⟨fun _ m => if_pos m.1,fun _ _ _ _ => rfl⟩)

theorem recover_high (u : x.m i ≠ h)
    (g : Stored P x.bank (x.part (x.m i)) (x.m i) x.q M (x.nodes (x.m i))) :
    let y := descend x h l z
    Stored P y.bank (y.part (y.m i)) (y.m i) y.q M (y.nodes (y.m i)) := by
  dsimp only
  have s := w.outside u
  have y : (descend x h l z).nodes (x.m i) = x.nodes (x.m i) :=
    if_neg (show x.m (x.m i) ≠ h by rwa [w.valid.fixed])
  rw [s,old_m u,y]
  have e : ∀ j, x.part (x.m i) j → ¬x.part h j := fun _ a b => u (a.symm.trans b)
  exact ((retained x h z.inner).sub e).stored (g.congr rfl
    ⟨fun _ m => if_neg (e _ m),fun _ _ _ _ => rfl⟩)

theorem real (i : V) :
    let y := descend x h l z
    ∃ P M, Stored P y.bank (y.part (y.m i)) (y.m i) y.q M (y.nodes (y.m i)) := by
  by_cases u : x.m i = h
  · obtain ⟨_,_,_,_,_,_,v⟩ := w.old
    exact ⟨_,_,w.recover_low v u⟩
  obtain ⟨P,M,v⟩ := w.valid.real i
  exact ⟨_,_,w.recover_high u v⟩

theorem equal (i j : V) (u : (descend x h l z).m i = (descend x h l z).m j) :
    (descend x h l z).depth i = (descend x h l z).depth j := by
  simp only [descend,w.valid.equal i j (w.finer u),w.finer u]

theorem nonneg (i : V) : 0 ≤ (descend x h l z).depth i := by
  simp only [descend]
  split
  · exact add_nonneg (w.valid.nonneg i) (le_of_lt w.positive)
  exact w.valid.nonneg i

theorem bounded (i : V)
    (g : t.threshold ≤ size ((descend x h l z).part ((descend x h l z).m i))) :
    t.within ((descend x h l z).depth i) := by
  have e : t.threshold ≤ size (x.part (x.m i)) :=
    g.trans (size_mono fun _ => w.finer)
  simp only [descend]
  split
  next u =>
    rw [w.valid.equal i h (u.trans w.fixed.symm)]
    exact w.allowed (by rwa [u] at e)
  exact w.valid.bounded i e

theorem budget :
    ∃ p q, Account t.threshold (descend x h l z).bank All p q ∧
      a = p+(withdraw x h z).1 ∧ b = q+(withdraw x h z).2 := by
  obtain ⟨_,_,_,_,u,v,e,r⟩ := w.valid.accounts h
  obtain ⟨_,_,g,m,n⟩ := w.disk.redeem w.fixed u
  have t : DisjointUnion All (x.part h) (fun i => ¬x.part h i) :=
    ⟨fun i => iff_of_true trivial (Classical.em _), fun _ m n => n m⟩
  exact ⟨_,_,.join t (g.same (restored x h z.inner)) (v.same (retained x h z.inner)),
    by omega,by omega⟩

theorem next :
    ∃ p q, Valid t (descend x h l z) p q ∧
      a = p+(withdraw x h z).1 ∧ b = q+(withdraw x h z).2 := by
  obtain ⟨_,_,u,m,n⟩ := w.budget
  exact ⟨_,_,⟨w.fixed_new,w.equal,w.nonneg,w.bounded,w.real,u⟩,m,n⟩

end Opened

end
end FastLDMI.Tier.Traverse
