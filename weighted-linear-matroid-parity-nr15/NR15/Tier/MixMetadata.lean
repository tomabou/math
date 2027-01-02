import NR15.Tier.MixGrade
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Market
open NR53 NR53.Phys NR53.Wedge NR53.Wedge.Recover NR53.Branched
open NR53.Front Finset Matrix NR53.Skew NR53.Skew.Hubs Classical
open NR15.Root.Tags NR15.Tier.Deal NR15.Digit
open NR15.Tier.Wire.Reader (Image run cabinet)
variable {F : Type} [Field F] [DecidableEq F] {σ : ℝ}
open NR15.Flag.Ordered NR15.Root

abbrev Gallery (F : Type) := Blend F × Tape
namespace Gallery
variable (a : Gallery F)
abbrev n := Tape.size a.2
abbrev m := Tape.dark a.2
abbrev src := Tape.src a.2

def roots : Mem ℕ :=
  plant 0 (Blend.n a.1) (fun k => decide (Blend.role a.1 k = 1))
    (Blend.owner a.1) (Tape.loc a.2)

def address (v : Mem ℕ) (k : ℕ) :=
  if Blend.role a.1 (src a k) = 2 then v (Blend.owner a.1 (src a k)) else k

def metadata : Meta :=
  (tab 0 (n a) (fun k => Blend.role a.1 (src a k)),tab 0 (n a) (address a (roots a)),
   tab 0 (n a) (fun k => Blend.grade a.1 (src a k)))

def view (G : Grid F) : Port.View F := ((n a,m a),G,metadata a)
end Gallery

namespace Hybrid
variable (b : Hybrid F) (α : Passes F σ) (β : SignedTerminal.Solver α)

abbrev gallery : Gallery F := (b.blend α β,b.route α β)

theorem slot_role (i : b.J) (y : b.Y α β i) :
    Blend.role (b.blend α β) (b.slot α β i y).val = (if b.o α β i = y then 1 else 2) := by
  rw [Blend.role,b.off_slot,ite_eq_right (Nat.succ_ne_zero _),b.grade_slot]
  simp only [b.rank_iff]

theorem role (u : b.Plain α β) (h : b.present α β u) :
    Blend.role (b.blend α β) (b.ref α β u).val = Port.sort u := by
  rcases u with ((k|i)|⟨i,y⟩)
  · exact ite_eq_left (b.a.d.absent α β k (b.a.d.private_axis k h))
  · exact (b.slot_role α β i _).trans (ite_eq_left rfl)
  exact (b.slot_role α β i y).trans (ite_eq_right h)

theorem grade (u : b.Plain α β) (h : b.present α β u) :
    Blend.grade (b.blend α β) (b.ref α β u).val = Port.price (b.rank α β) u := by
  rcases u with ((k|i)|⟨i,y⟩)
  · change Blend.grade (b.blend α β) k.val = 0
    rw [Blend.grade,ite_eq_right (Bool.eq_false_iff.mp
      (b.off_unit α β k (b.a.d.private_axis k h)))]
    exact (b.shown.raw _ (b.raw_unit k (b.a.d.private_axis k h))).2.1
  · exact (b.grade_slot α β i (b.o α β i)).trans (b.zero α β i)
  exact b.grade_slot α β i y

theorem root (i : b.J) : Gallery.roots (b.gallery α β) (key i) = b.idAt α β (.inl (.inr i)) := by
  apply plant_at
  · exact ⟨_,(b.slot α β i (b.o α β i)).isLt,decide_eq_true
      ((b.slot_role α β i (b.o α β i)).trans (ite_eq_left rfl)),b.owner_slot α β _ _⟩
  intro j l t e
  let k : Fin b.n := ⟨j,l⟩
  obtain ⟨y,z⟩ := (b.a.d.slots α β i k).mpr ((b.a.d.boss_iff α β i k).mp e)
  have u : Blend.role (b.blend α β) (b.slot α β i y).val = 1 :=
    congrArg (fun j => Blend.role (b.blend α β) (Fin.val j)) z |>.trans (of_decide_eq_true t)
  rw [b.slot_role] at u
  have w : b.o α β i = y := by split at u <;> first | assumption | contradiction
  subst y
  exact congrArg (b.loc α β) z.symm

theorem owning (u : b.Plain α β) (h : b.present α β u) :
    Gallery.address (b.gallery α β) (Gallery.roots (b.gallery α β)) (b.idAt α β u) =
      b.idAt α β (Port.stem u) := by
  have bb : Gallery.src (b.gallery α β) (b.idAt α β u) = (b.ref α β u).val :=
    b.reverse_id α β u h
  rw [Gallery.address,bb]
  change (if Blend.role (b.blend α β) _ = 2 then
    Gallery.roots (b.gallery α β) (Blend.owner (b.blend α β) _) else _) = _
  rw [b.role α β u h]
  rcases u with ((k|i)|⟨i,y⟩)
  · rfl
  · rfl
  exact (congrArg (Gallery.roots (b.gallery α β)) (b.owner_slot α β i y)).trans (b.root α β i)

end Hybrid
end NR15.Tier.Market

