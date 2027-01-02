import NR53.Cursor
import NR53.CursorLoop
import NR53.FixedLogic
import NR53.ScanIds

/-! Shared control data. The size and each slot of each bucket are
read by instructions. Only the live-slot arrays and a single hit flag
are visible to the scheduler. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Cursor
open Finset UMP.HI
variable {F X Y S V : Type} [Field F] [DecidableEq F]

abbrev Buffer (Z : Type) := ℕ × Mem Ids × Z
abbrev Header := ℕ × ℕ × ℕ × ℕ
def header (m : Model S V) (r k : ℕ) : Header := (m.width,m.inputs,r,k)

def frontSize (inputs r k : ℕ) := if k%2 = 0 then inputs else r

def constCode {f : X → Y} (h : Fixed F f) := (quick h).choose

@[simp] theorem constCode_val {f : X → Y} (h : Fixed F f) (x : X) :
    (constCode h).val x = f x := (quick h).choose_spec _

variable {Z : Type} {m : Model S V} {D : Task S V (Buffer Z)}

def live (F Z : Type) [Field F] [DecidableEq F] : Quick F (Buffer Z) Bool :=
  constCode (Fixed.left.eq (.num 0))

def stopAt {l : X × Buffer Z → ℕ} (h : Fixed F l) : Quick F (Point X (Buffer Z)) Bool :=
  have v := Fixed.var (F := F) (X := Point X (Buffer Z))
  constCode ((v.snd.fst.eq (.num 0)).both (v.fst.snd.lt ((v.fst.fst.pair v.snd).seq h)))

structure Visible (D : Task S V (Buffer Z)) : Prop where
  zero : ∀ s y, D.current s y → y.1 = 0
  pos : ∀ s k i j y, D.found s k i j y → y.1 ≠ 0
  size : ∀ s y, D.current s y → ∀ i, (y.2.1 i).1 = D.sizes s i

theorem Visible.live_ok (v : Visible D) : Live D (live F Z) where
  ready := by intro s y r; simp [live,v.zero _ _ r]
  stop := by intro s k i j y r; simp [live,v.pos _ _ _ _ _ r]

theorem Visible.check (v : Visible D) {l : X × Buffer Z → ℕ} {P : ℕ → S → Prop}
    {a : X} {L : S → ℕ} (h : Fixed F l)
    (e : ∀ s y, D.current s y → l (a,y) = L s) : Checks D a (stopAt h) P L where
  read := by intro i s y _ r; simp [stopAt,v.zero _ _ r,e _ _ r]
  halt := by intro i s k u w y r; simp [stopAt,v.pos _ _ _ _ _ r]

theorem Visible.slots (v : Visible D) {P : ℕ → S → Prop} {a : X} {u : X → ℕ}
    (h : Fixed F u) :
    Checks D a (stopAt ((Fixed.right.snd.fst.get (Fixed.left.seq h)).fst)) P
      (fun s => D.sizes s (u a)) := v.check _ (fun _ _ r => v.size _ _ r _)

end NR53.Cursor
