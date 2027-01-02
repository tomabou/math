import NR15.Tier.MixFunc
/-! Multiply the two rectangular sides in sequence. Only the first
pass uses the full physical width as an external dimension. -/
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

namespace Gallery
variable (a : Gallery F) (R : ℕ)

abbrev width := Blend.n a.1
abbrev height := Blend.cut a.1
def charge (i j : ℕ) := Mixed.price a.1.2 j + Mixed.price a.1.2 i
def initial := rectangle (width a) (height a) (fun i j =>
  if charge a i j = 0 then Fold.edgeAt (height a) (Mixed.row a.1.2) j i else 0)
abbrev colors := (a.1,Blend.shades a.1)
def leftIn : Passage F := (((R,width a),true),colors a,initial a)
def left := rectangle (m a) (width a)
  (fun i j => Passage.entry (leftIn a R) j (src a i))
def rightIn : Passage F := (((R,m a),false),colors a,left a R)
def result := rectangle (m a) (n a)
  (fun i j => Passage.entry (rightIn a R) i (src a j))
def output := view a (result a R)

end Gallery

namespace Hybrid
variable (b : Hybrid F) (α : Passes F σ) (β : SignedTerminal.Solver α) (R : ℕ)

abbrev form := (matrixForm b.a.d.trim.form).val
abbrev initial := Gallery.initial (b.gallery α β)
abbrev left := Gallery.left (b.gallery α β) R
abbrev output := Gallery.output (b.gallery α β) R

theorem initial_at (i j : Fin b.n) (h : j.val < Digit.height b.a.d.x) :
    b.initial α β i.val j.val = b.form (b.raw j) (b.raw i) := by
  have q : i.val < Gallery.width (b.gallery α β) := i.isLt
  have t : j.val < Gallery.height (b.gallery α β) := h
  rw [initial,Gallery.initial,rectangle_in _ q t]
  exact (b.shown.trim b.valid j i).symm

theorem left_at (u : b.Plain α β) (h : b.present α β u) (k : Fin b.n)
    (m : b.idAt α β u < b.black α β) :
    b.left α β R (b.idAt α β u) k.val = b.form (b.vectors α β u) (b.raw k) := by
  have i : b.idAt α β u < Gallery.m (b.gallery α β) := m
  have j : k.val < Gallery.width (b.gallery α β) := k.isLt
  have p : b.shade α β (b.ref α β u) = true :=
    (b.numbered α β _ (b.back α β u h).1).2.2.mp m
  have t := b.applied α β (R:=R) (D:=b.n) (G:=b.initial α β)
    (dark:=true) (k:=b.ref α β u) (fun _ => p) k.isLt
    (b.form.flip (b.raw k)) (fun v s => b.initial_at α β k v (s rfl))
  rw [b.realize α β u h] at t
  have z : Gallery.src (b.gallery α β) (b.idAt α β u) = (b.ref α β u).val :=
    b.reverse_id α β u h
  rw [left,Gallery.left,rectangle_in _ i j,z]
  exact t

theorem contacts : b.CorrectRows α β (Gallery.result (b.gallery α β) R) := by
  intro u v h e m
  have i : b.idAt α β u < Gallery.m (b.gallery α β) := m
  have j : b.idAt α β v < Gallery.n (b.gallery α β) := (b.id_bij α β).mapsTo e
  have t := b.applied α β (R:=R) (G:=b.left α β R) (dark:=false)
    (k:=b.ref α β v) (fun w => (Bool.false_ne_true w).elim) m
    (b.form (b.vectors α β u)) (fun k _ => b.left_at α β R u h k m)
  rw [b.realize α β v e] at t
  have z : Gallery.src (b.gallery α β) (b.idAt α β v) = (b.ref α β v).val :=
    b.reverse_id α β v e
  rw [Gallery.result,rectangle_in _ i j,z]
  exact t

theorem port :
    Port.Stored (b.matrix α β) b.a.d.singles (b.o α β) (b.rank α β) (b.ink α β)
      (b.idAt α β) (b.output α β R) :=
  b.stored α β (b.contacts α β R)

end Hybrid
end NR15.Tier.Market
