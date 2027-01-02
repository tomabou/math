import NR15.Flag.AtlasSquare

/-! Both applications share the same fee bound, including
all rectangular materialization work. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Bottom.Pass.Atlas
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR53.Skew NR15.Run Finset Numerical Module
open NR15.Tier
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {ι : Type*} {T : ι → ℝ} {N R : ℕ}



open Course Sight Vault Echo
variable {δ : ℝ} {u : Bool}

variable {i j k h l t : ℕ}

variable {a : ι → Frame F} (pos : 0 < δ)

def ready (δ : ℝ) (x : Frame F) :=
  Echo.safe δ (sheet x false (initial x)) ∧ Echo.safe δ (sheet x true (Atlas.transpose x))
def fee (δ : ℝ) (x : Frame F) := Parcel.tax δ (width x) (rows x) (depth x)
variable (b : Budget T) (ok : ∀ i, ready δ (a i)) (w : ∀ i, fee δ (a i) ≤ T i)

include pos w
theorem charge (u : Bool) (i : ι) : Echo.price δ (p (a i) u) (depth (a i)) ≤ T i :=
  (Parcel.included pos _).trans (w i)

theorem covered (u : Bool) (i : ι) : Echo.area (p (a i) u) ≤ T i :=
  (Parcel.covers (p:=p (a i) u) pos).trans (w i)

include b ok
theorem paid_single : Paid F a (single ∘ a) T := by
  have x := Paid.input (F:=F) (a:=a) (T:=T)
  have f := (Fixed.bit (X:=Frame F) (F:=F) false).paid a b
  exact (x.pair (f.pair (paid_initial b (covered pos w false)))).seq
    (paid_apply pos b (fun i => (ok i).1) (charge pos w false) (covered pos w false))

theorem paid_transpose : Paid F a (Atlas.transpose ∘ a) T := by
  let X := Frame F × Grid F
  have d : Fixed F (fun z : X => D (p z.1 true)) := by circuit
  have m : Fixed F (fun z : X => rows z.1) := by circuit
  have g : Fixed F (fun z : (X × ℕ) × ℕ => z.1.1.2 z.2 z.1.2) := by circuit
  exact (Paid.input.pair (paid_single pos b ok w)).seq
    (d.payRect m g _ b (fun i => area_covers (covered pos w true i)))

theorem paid_pairs : Paid F a (pairs ∘ a) T := by
  have x := Paid.input (F:=F) (a:=a) (T:=T)
  have f := (Fixed.bit (X:=Frame F) (F:=F) true).paid a b
  exact (x.pair (f.pair (paid_transpose pos b ok w))).seq
    (paid_apply pos b (fun i => (ok i).2) (charge pos w true) (covered pos w true))

end NR15.Flag.Ordered.Bottom.Pass.Atlas
