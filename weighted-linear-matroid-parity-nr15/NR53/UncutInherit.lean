import NR53.UncutIssued
import NR53.MassBalance
import NR53.ActivityInherit
import NR53.RectPin

/-! Transport the pivot rule for the mathematical forest to the one-based class tables used by the two physical loops. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys
open Finset Matrix Skew Skew.Hubs Front Wedge Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s r : Fin n → ℤ} {h h' : Fin n → Pile F} {j i k : Fin n} {L G : Set (Fin n)}
  {a b root : Fin n → Fin n} {A B C : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
  {u v : Fin n → Fin n → F} {x y : Fin n → F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}
variable {U H : Type} {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)}
  {o : H → Prop} {t : ℕ}
variable [Fintype U] {E : R.Resolution}
variable [DecidableEq F] {z : Cabinet F} {f : Grid F} {b₀ m : ℕ}
namespace Uncut
open Front.Look
variable {v₀ : Held.Frame F} {b₁ : Pocket F} {w : Look R z P}
  {X : Type} {j₀ : ℕ}
open Held.Online.Sweep
variable {d e : Held.Offset F} {α : Fin n → Fin n} {g₀ : Fin n → F}
  {v₁ : Held.Frame F} {r₀ : Tops F} {t₀ : ℕ}
open Held.Online.Flex
variable {p₀ u₀ : Mem ℕ} {g₁ : Mem Bool}
open Bands
variable {β : Fin n → Fin n} {slot : Mem ℕ}
open Held.Online.Flex.Mass
open Stages Packing

def LinkedAt (n m : ℕ) (α β : Fin n → Fin n) :=
  ∀ i : Fin n, α i = i → IndexStack.wide (α i) {j | α j = α i} →
    (∀ j : Fin n, j.val < m → β j = β i → α j = α i) →
    Bands.linked (side (small n m)) (α i) (β i)

theorem Labels.big (v : Labels α p₀) (c : Classes (n+1) p₀) (i : Fin n)
    (x : p₀ (i.val+1) = i.val+1) (y : Large (n+1) p₀ (i.val+1)) :
    IndexStack.wide (α i) {j | α j = α i} := by
  have l := Nat.succ_lt_succ i.isLt
  obtain ⟨j,h,g,e⟩ := c.mate _ l (Nat.succ_ne_zero _)
  have f : j ≠ i.val+1 := fun s => e (s.trans x.symm)
  have b : ∃ k < n+1, p₀ k = p₀ (i.val+1) ∧ k ≠ i.val+1 ∧ k ≠ j := by
    by_contra q
    apply (small_iff l h g f.symm).mpr _ y
    intro k z d
    by_cases v : k = i.val+1
    · exact Or.inl v
    exact Or.inr (by_contra fun s => q ⟨k,z,d,v,s⟩)
  obtain ⟨k,t,w,r,u⟩ := b
  have m : α i = i := Fin.ext (Nat.succ.inj ((v.axis i).symm.trans x))
  cases j with
  | zero => rw [v.zero,x] at g;omega
  | succ j =>
    cases k with
    | zero => rw [v.zero,x] at w;omega
    | succ k =>
      let a : Fin n := ⟨j,Nat.lt_of_succ_lt_succ h⟩
      let d : Fin n := ⟨k,Nat.lt_of_succ_lt_succ t⟩
      refine ⟨a,d,(v.members a i).mp g,(v.members d i).mp w,?_,?_,?_⟩
      · exact fun h => f (congrArg (fun l : Fin n => l.val+1) (h.trans m))
      · exact fun h => r (congrArg (fun l : Fin n => l.val+1) (h.trans m))
      exact fun h => u (congrArg (fun l : Fin n => l.val+1) h.symm)

theorem Labels.nested (v : Labels α p₀) (f : Labels β u₀)
    (c : Crossing (n+1) (m+1) p₀ u₀) (d : LinkedAt n m α β) :
    Nested (n+1) (m+1) p₀ u₀ := by
  refine ⟨c,?_⟩
  rintro (_|i) h g t
  · exact (c.fine.origin_small g).elim
  obtain ⟨l,e⟩ := rep_iff.mp h
  let k : Fin n := ⟨i,Nat.lt_of_succ_lt_succ l⟩
  have a : α k = k := Fin.ext (Nat.succ.inj ((v.axis k).symm.trans e))
  have w := d k a (v.big c.fine k e g) (by
    intro j y r
    exact (v.members j k).mp ((t _ (Nat.succ_lt_succ y) ((f.members j k).mpr r)).trans e.symm))
  rw [f.axis k]
  rw [a] at w
  rcases w with z|⟨s,q⟩
  · exact Or.inl (congrArg (fun l : Fin n => l.val+1) z)
  simp [side,small] at s q
  exact Or.inr ⟨Nat.succ_lt_succ s,Nat.succ_le_succ q⟩

/-! The pivot condition for the two physical transfers follows from the scanner's actual normalization rule and the child seen in the saved forest. It is not an extra assumption on a sequence of commands. -/
theorem already (w : Look R z P) (i : Fin n) (d : w.guide.stage.level i ≠ 2) :
    w.guide.stage.pin i = Wedge.home R i :=
  ite_eq_right (mt (w.guide.hot i).mpr d)

theorem not_popped (w : Look R z P) (i : Fin n) (d : w.guide.stage.level i = 2) :
    Wedge.home w.peel.hubs i = w.guide.stage.pin i := by
  have e : ¬ w.opening (w.parts.ofAxis i) := fun x => by have := w.shortening i x;omega
  exact (Released.kept w.peel e).1

theorem connected_before (w : Look R z P) (a : Bands.Ordered n z) :
    LinkedAt n z.1.1.1.1.1.2 (Wedge.home R) w.guide.stage.pin := by
  intro i _ y d
  by_cases v : w.guide.stage.level i = 2
  · have q : {j | Wedge.home R j = Wedge.home R i} = {j | R.ofAxis j = R.ofAxis i} :=
      Set.ext (fun _ => home_iff _ _ _)
    rw [q] at y
    apply w.retain a i v ⟨y⟩
    intro j h t
    have l : j.val < z.1.1.1.1.1.2 := by simpa [Look.dye,side,small] using t
    exact (home_iff _ _ _).mp (d j l (w.guide.stage.member.mp h))
  exact Or.inl (already w i v).symm

theorem connected_after (w : Look R z P) (a : Bands.Ordered n z) :
    LinkedAt n z.1.1.1.1.1.2 (Wedge.home w.peel.hubs) w.guide.stage.pin := by
  intro i _ y d
  refine (child_seen w.peel i).path (w.roots_ordered a _) y ?_
  intro j h t
  have l : j.val < z.1.1.1.1.1.2 := by simpa [Look.dye,side,small] using t
  exact d j l (congrArg Subtype.val h)

theorem large_stage (w : Look R z P) (h : Denotes z n b₁) (v : Held.Frame F)
    (a : Bands.Ordered n z) : Wooded (n+1) (z.1.1.1.1.1.2+1) (labels (control z v b₁)) := by
  apply (marks_stage w h v).binary
  intro i
  have d := ((w.roots_ordered a) (w.parts.ofAxis i)).thin.small
  have q : {j | w.guide.stage.pin j = w.guide.stage.pin i} =
      {j | w.parts.ofAxis j = w.parts.ofAxis i} := Set.ext (fun _ => home_iff w.parts _ _)
  rw [q]
  exact d

theorem nested_before (w : Look R z P) (h : Denotes z n b₁) (v : Held.Frame F)
    (a : Bands.Ordered n z) :
    Nested (n+1) (z.1.1.1.1.1.2+1) (owners z) (labels (control z v b₁)) :=
  (owner_labels w.state.root.data).nested (marks_stage w h v) (crossing_before w h v a)
    (connected_before w a)

theorem nested_after (w : Look R z P) (h : Denotes z n b₁) (v : Held.Frame F)
    (a : Bands.Ordered n z) :
    Nested (n+1) (z.1.1.1.1.1.2+1) (owners (hopBack z)) (labels (control z v b₁)) :=
  (owner_labels w.next.root.data).nested (marks_stage w h v) (crossing_after w h v a)
    (connected_after w a)

end Uncut

end NR53.Phys
