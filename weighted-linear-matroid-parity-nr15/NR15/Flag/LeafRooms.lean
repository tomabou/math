import NR15.Flag.LeafCold
import NR15.Flag.LeafPayment
import NR53.UncutActive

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

open Branched.Rescan.Period
theorem Labels.wooded_layer (a : InputOK R z.1.1.1.1) (v : Layered n z)
    (l : Labels (Wedge.home R) p₀) : Wooded (n+1) (z.1.1.1.1.1.2+1) p₀ := by
  apply l.binary
  intro i
  have v' := (((layered_iff a).mp v) (R.ofAxis i)).thin.small
  have w : {j | Wedge.home R j = Wedge.home R i} = {j | R.ofAxis j = R.ofAxis i} :=
    Set.ext fun _ => home_iff _ _ _
  rw [w]
  exact v'

/-! The two changes of partition in a real stop satisfy the generic transfer conditions using the owner arrays and the old-forest invariant. -/
theorem crossing_before_layer (w : Look R z P) (h : Denotes z n b₁) (v : Held.Frame F)
    (a : Layered n z) :
    Crossing (n+1) (z.1.1.1.1.1.2+1) (owners z) (labels (control z v b₁)) := by
  have q := owner_labels w.state.root.data
  refine ⟨Nat.succ_le_succ w.state.root.data.bound,q.classes R,classes_stage w h v,
    q.refines (marks_stage w h v) ?_,q.wooded_layer w.state.root.data a⟩
  intro i
  apply w.guide.joined.mpr
  exact congrArg w.guide.pin (R.own (R.ofAxis i))

theorem crossing_after_layer (w : Look R z P) (h : Denotes z n b₁) (v : Held.Frame F)
    (a : Layered n z) :
    Crossing (n+1) (z.1.1.1.1.1.2+1) (owners (hopBack z)) (labels (control z v b₁)) := by
  have q := owner_labels w.next.root.data
  refine ⟨Nat.succ_le_succ w.state.root.data.bound,q.classes w.peel.hubs,classes_stage w h v,
    q.refines (marks_stage w h v) ?_,q.wooded_layer (z:=hopBack z) w.next.root.data (a.hop w)⟩
  intro i
  exact congrArg Subtype.val (w.peel.parent i)

theorem connected_before_layer (w : Look R z P) (a : Layered n z) :
    LinkedAt n z.1.1.1.1.1.2 (Wedge.home R) w.guide.stage.pin := by
  intro i _ y d
  by_cases v : w.guide.stage.level i = 2
  · have q : {j | Wedge.home R j = Wedge.home R i} = {j | R.ofAxis j = R.ofAxis i} :=
      Set.ext (fun _ => home_iff _ _ _)
    rw [q] at y
    apply w.retained_layer a i v ⟨y⟩
    intro j h t
    have l : j.val < z.1.1.1.1.1.2 := by simpa [Look.dye,side,small] using t
    exact (home_iff _ _ _).mp (d j l (w.guide.stage.member.mp h))
  exact Or.inl (already w i v).symm

theorem large_stage_layer (w : Look R z P) (h : Denotes z n b₁) (v : Held.Frame F)
    (a : Layered n z) : Wooded (n+1) (z.1.1.1.1.1.2+1) (labels (control z v b₁)) := by
  apply (marks_stage w h v).binary
  intro i
  have d := ((a.root w) (w.parts.ofAxis i)).thin.small
  have q : {j | w.guide.stage.pin j = w.guide.stage.pin i} =
      {j | w.parts.ofAxis j = w.parts.ofAxis i} := Set.ext (fun _ => home_iff w.parts _ _)
  rw [q]
  exact d

theorem nested_before_layer (w : Look R z P) (h : Denotes z n b₁) (v : Held.Frame F)
    (a : Layered n z) :
    Nested (n+1) (z.1.1.1.1.1.2+1) (owners z) (labels (control z v b₁)) :=
  (owner_labels w.state.root.data).nested (marks_stage w h v) (crossing_before_layer w h v a)
    (connected_before_layer w a)


def floorFlag (z : Cabinet F) : Mem Bool :=
  fun i => decide (i ≠ 0 ∧ (z.2 (i-1)).2.1 = 0)

theorem floor_iff {i : Fin n} : floorFlag z (i.val+1) = true ↔ (piles n z i).2.1 = 0 := by
  simp [floorFlag,piles]

theorem connected_child (w : Look R z P) (a : Layered n z) (i : Fin n)
    (r : floorFlag (hopBack z) (i.val+1) ≠ true)
    (y : IndexStack.wide (Wedge.home w.peel.hubs i)
      {j | Wedge.home w.peel.hubs j = Wedge.home w.peel.hubs i})
    (d : ∀ j : Fin n, j.val < z.1.1.1.1.1.2 → w.guide.stage.pin j = w.guide.stage.pin i →
      Wedge.home w.peel.hubs j = Wedge.home w.peel.hubs i) :
    Bands.linked w.dye (Wedge.home w.peel.hubs i) (w.guide.stage.pin i) := by
  have q := Nat.pos_of_ne_zero (mt floor_iff.mpr r)
  rw [StepView.newpile w] at q
  refine child_route w.peel i (a.root w) q y ?_
  intro j h t
  have l : j.val < z.1.1.1.1.1.2 := by simpa [Look.dye,side,small] using t
  exact d j l (congrArg Subtype.val h)

theorem pivot_after (w : Look R z P) (h : Denotes z n b₁) (v : Held.Frame F)
    (a : Layered n z) :
    Leaf.Pivot (n+1) (z.1.1.1.1.1.2+1) (owners (hopBack z)) (labels (control z v b₁))
      (floorFlag (hopBack z)) := by
  have f := marks_stage w h v
  have u := owner_labels w.next.root.data
  have c := crossing_after_layer w h v a
  rintro (_|i) r g t l
  · exact (c.fine.origin_small t).elim
  obtain ⟨e,j⟩ := rep_iff.mp g
  let k : Fin n := ⟨i,Nat.lt_of_succ_lt_succ e⟩
  have b : Wedge.home w.peel.hubs k = k := Fin.ext (Nat.succ.inj ((u.axis k).symm.trans j))
  have y := connected_child w a k r (u.big c.fine k j t) (by
    intro j y q
    exact (u.members j k).mp ((l _ (Nat.succ_lt_succ y) ((f.members j k).mpr q)).trans
      (rep_iff.mp g).2.symm))
  rw [f.axis k]
  rw [b] at y
  rcases y with z|⟨s,q⟩
  · exact Or.inl (congrArg (fun l : Fin n => l.val+1) z)
  simp [Look.dye,side,small] at s q
  exact Or.inr ⟨Nat.succ_lt_succ s,Nat.succ_le_succ q⟩

theorem stopped (w : Look R z P) (h : Denotes z n b₁) (v : Held.Frame F) :
    Leaf.Stop (n+1) (owners (hopBack z)) (labels (control z v b₁)) (bright w)
      (floorFlag (hopBack z)) (floorFlag z) := by
  have u := owner_labels w.next.root.data
  have f := marks_stage w h v
  rintro (_|i) g y q
  · simp [floorFlag] at q
  obtain ⟨e,j⟩ := rep_iff.mp g
  let k : Fin n := ⟨i,Nat.lt_of_succ_lt_succ e⟩
  have c : w.guide.stage.level k ≠ 2 := mt (bright_iff w k).mpr (Bool.eq_false_iff.mp y)
  obtain ⟨d,_,m⟩ := w.flat_after c (floor_iff (i:=k) |>.mp q)
  refine ⟨floor_iff.mpr d,?_⟩
  rintro (_|l) t b
  · rw [f.zero] at b;omega
  let a : Fin n := ⟨l,Nat.lt_of_succ_lt_succ t⟩
  have z₀ := (f.members a k).mp (b.trans j.symm)
  have l₀ : w.parts.ofAxis a = w.parts.ofAxis k := (home_iff w.parts _ _).mp z₀
  have x : Wedge.home w.peel.hubs a = w.guide.stage.pin a :=
    (Released.kept w.peel (i:=a) (by rwa [l₀])).1
  rw [u.axis a,x,← f.axis a]
  exact b

end Uncut
end NR53.Phys
