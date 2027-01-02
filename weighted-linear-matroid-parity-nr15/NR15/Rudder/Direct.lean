import NR15.Rudder.Sum
import NR15.Rudder.Lift
import NR15.Rudder.Write
import NR15.Rudder.Book
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Rudder

open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest Matrix Finset
open NR53.Postorder NR53.Postorder.Split NR53.Contacts.Remap
open NR53.Branched NR53.Branched.Refill NR15.Spur NR15.Hull
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b l t k : ℕ} {κ : Replace.Packet F} {m : Mem Bool}
  {p₀ : Mem ℕ} {D : Postorder.Split.Table}
  {ι : Type*} {S U : ι → ℝ} {δ : ℝ}
  {f : ι → Replace.Packet F} {g : ι → Mem Bool}
  {p : ι → Mem ℕ} {a : ι → Postorder.Split.Table}
  {n₀ d₀ h₀ N₀ Q₀ k₀ q₀ t₀ : ι → ℕ} {e : ι → Bool}
  {scale : ι → Mouth.Scale} {key : ι → Mem ℕ}

open NR15.Fathom
variable {A : Type} {z : ι → A} {x : ι → Refill.File F}
    {vs : ι → Fast.Ranges} {sel : ι → Mem Bool} {u : ι → Grid F × Grid F}
    {b₀ : ι → ℕ} {q : ι → Log.Pair F} {v : ι → Bool}


open NR15.Root.High.Logbook
def built (x : Ship F) := pair x.1.1.1 x.1.1.2 (ready x).1 (ready x).2.1 (ready x).2.2
def direct (x : Ship F) (u : Grid F × Grid F) :=
  act x.1.1.1 x.1.1.2 x.2.2.2.1 (built x) u

def Scheduled (n d N H Q : ℕ) (s : Mouth.Scale) (κ : Replace.Packet F) (D : Postorder.Split.Table)
    (p₀ : Mem ℕ) (m : Mem Bool) (y : Mem ℕ) (e : Bool) (B : ℕ) : Prop :=
  ∃ (_ : NeZero n) (μ : Fin n → Prop), Hull.Given n d N H Q κ D p₀ μ m ∧
    Uniform κ (fun i : Fin n => y i.val) ∧ Sized n d s ∧
    total n s κ (keep s κ μ (fun i => y i.val) e false) ≤ B

variable {B : ℕ} {s : Mouth.Scale} {y : Mem ℕ} {c : Bool}

theorem Scheduled.permit (v : Scheduled n d N H Q s κ D p₀ m y c B) :
    Hull.Permit n d N H Q κ D p₀ m := by
  obtain ⟨a,u,h,-⟩ := v
  exact ⟨a,u,h⟩

theorem Scheduled.used (v : Scheduled n d N H Q s κ D p₀ m y c B) :
    usage n d (built (setup n d s κ D p₀ m y c false)) ≤ B := by
  obtain ⟨a,μ,h,w,j,b⟩ := v
  exact (billed h (fun o z => prepared_eq h w z s c false) j).trans b

theorem transported [NeZero n] {μ : Fin n → Prop} {K : Matrix (Fin n) (Fin n) F}
    {U : Grid F × Grid F} (h : Hull.Given n d N H Q κ D p₀ μ m)
    (v : Uniform κ (fun i : Fin n => y i.val)) (w : Handoff.Twin d n K U)
    (s : Mouth.Scale) (c : Bool) :
    Handoff.Twin d n (Repair.transport
      (drive c (productAt n κ (keep s κ μ (fun i => y i.val) c false))) K)
      (direct (setup n d s κ D p₀ m y c false) U) := by
  have t := traced_packet h (fun o b => prepared_eq h v b s c false)
  exact apply_log t (Filtered.unit (fun i d _ => h.ordered.unit i d)) w c


end NR15.Rudder
