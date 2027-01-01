import FastLDMI.Audit.Matoya.Constructors
import FastLDMI.Audit.Field.Bounds

/-!
# Computing the limit of a cursor without padding either input array

The static header in a shifted phase absorbs both one-place increases
of the private dimensions into its final literal. Even when the limit
is zero the three reads, three multiplications and three additions run.
-/
namespace FastLDMI.Audit.Matoya
open LDMI
set_option synthInstance.maxSize 2500
set_option maxHeartbeats 420000
variable {K A B C D I : Type}

open FieldCheck
def measure (D : Dimensions) (u : Header) : Report K ℕ :=
  let a := u.pub.val*D.n
  let b := u.left.val*D.x
  let c := a+b
  let e := u.right.val*D.y
  let f := c+e
  ⟨f+u.offset.val,[.read 0,.scaleIndex u.pub.val D.n,.read 1,.scaleIndex u.left.val D.x,
    .addIndex a b,.read 2,.scaleIndex u.right.val D.y,.addIndex c e,.addIndex f u.offset.val],2⟩

variable {d : Axis I} {k : LoopBound d} {D : Dimensions} {h h' : Report K ℕ}

/-- The compilation phase fixes `b`, the shift of a static subprogram.
The equations certify the placement of each header. -/
def HeaderStep (D : Dimensions) (k : LoopBound d) (h : Report K ℕ) :=
  ∃ b, k.params = expand D b ∧ h = measure D (header b k.size.expr)

theorem HeaderStep.unique (x : HeaderStep D k h) (y : HeaderStep D k h') : h = h' := by
  obtain ⟨b,e,rfl⟩ := x
  obtain ⟨c,f,rfl⟩ := y
  have z := congrArg Dimensions.x (e.symm.trans f)
  have eq : b = c := by
    cases b <;> cases c <;> dsimp only [expand] at z <;> first | rfl | omega
  rw [eq]

theorem HeaderStep.make (K : Type) (x : realized D k) : ∃ h : Report K ℕ, HeaderStep D k h := by
  obtain ⟨b,h,_⟩ := x
  exact ⟨_,b,h,rfl⟩

theorem HeaderStep.erase (x : HeaderStep D k h) : h.erase = k.evaluate := by
  obtain ⟨b,g,_⟩ := id x
  obtain ⟨c,f,r⟩ := unshift k b g
  rw [x.unique (show HeaderStep D k (measure D (header c k.size.expr)) from ⟨c,f,rfl⟩)]
  exact r

theorem HeaderStep.fits (x : HeaderStep D k h) (L : ℕ) : h.Fits L := by
  obtain ⟨_,_,rfl⟩ := x
  simp [Report.Fits,measure,Step.fits]

theorem HeaderStep.count (x : HeaderStep D k h) : h.value = k.indices.length := by
  change h.erase.value = _
  rw [x.erase,k.full]
  exact k.size.exactSize

end FastLDMI.Audit.Matoya
