import NR53.WagtailChargeBounds
import NR53.RestartCopy

/-! The common physical output includes both the new flags and the length saved at each still-present virtual coordinate. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.UpperFile.Wave
open Matrix Finset Skew Wedge Spin Spin.Deferred Front
variable {F : Type} [Field F] [DecidableEq F] {α : Addresses}
variable {x : Wave F}
variable {r : Bool} {root ρ ρ' : Fin x.width → Fin x.width}
  {c : Upper (Fin x.width)} {π p q : Fin x.width → ℤ} {s : Fin x.width → Bool}
  {Δ : Set (Fin x.width)} {Z W : List (Fin x.width)} {w b : ℤ}
  {P₀ P₁ : FamilyOut F (Fin x.width)}
  {A C H : Form F (Fin x.width → F)}
  {A₀ A₁ : Ext F (Fin x.width → F) ≃ₗ[F] Ext F (Fin x.width → F)}
  {t y : Ext F (Fin x.width → F)}

open Crop

open Refill Phys Contacts.Remap Contacts.Remap.Runs.Short

def issueAt (x : Wave F) (α : Addresses) : Issue F := (x.packAt α,x.notes,x.mapAt)
def pullLengths (α : Addresses) (len : Mem ℕ) := tab 0 α.1.1 (fun i => len (α.2.1 i))
def forward (x : Wave F) (z : Restart.Labels) (len : Mem ℕ) :=
  let α := x.updateAt z
  ((x.answer,α),((x.cooledAt α,x.rangesAt α),z.output x.bitAt,z.signal F x.bitAt),
    x.virtualAt α,pullLengths α len)

def loaded (x : Wave F) (M : Mem (Pile F)) (z : Restart.Labels) (len : Mem ℕ) :=
  (x.inHand M,z,len)

theorem rekey_cost {ι : Type*} {T : ι → ℝ} (a : ι → Wave F) (v : ι → Addresses)
    (b₀ : Budget T) (n : ∀ i, ((v i).1.1:ℝ) ≤ T i) :
    Paid F (fun i => (v i,(a i).answer.2.1,(a i).cut))
      (fun i => ((a i).keysAt (v i),(a i).virtualAt (v i))) T := by
  let D := Addresses × Mem ℕ × Mem Bool
  have u := Fixed.var (F:=F) (X:=D)
  have p := Fixed.var (F:=F) (X:=D × ℕ)
  have k := p.fst.fst.snd.fst.get p.snd
  exact (u.fst.fst.fst.payTab (.num 0)
    (p.fst.fst.snd.snd.get (p.fst.snd.fst.get k)) _ b₀ n).pair
    (u.fst.fst.fst.payTab (.bit false) (p.fst.snd.snd.get k) _ b₀ n)

theorem lengths_cost {ι : Type*} {T : ι → ℝ} (v : ι → Addresses) (len : ι → Mem ℕ)
    (b₀ : Budget T) (n : ∀ i, ((v i).1.1:ℝ) ≤ T i) :
    Paid F (fun i => (v i,len i)) (fun i => pullLengths (v i) (len i)) T := by
  have u := Fixed.var (F:=F) (X:=Addresses × Mem ℕ)
  have p := Fixed.var (F:=F) (X:=(Addresses × Mem ℕ) × ℕ)
  exact u.fst.fst.fst.payTab (.num 0)
    (p.fst.snd.get (p.fst.fst.snd.fst.get p.snd)) _ b₀ n

end NR53.Branched.UpperFile.Wave
