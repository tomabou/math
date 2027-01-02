import NR15.Fathom.Ready
import NR15.Tier.MePaid
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Rudder

open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill NR15.Spur
open NR53.Postorder NR53.Postorder.Split NR53.Contacts.Remap
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b c k l a t q s u v r z x y : ℕ} [NeZero n]
  {i j : Fin n} {V : Fin n → F} {A B K W G : Matrix (Fin n) (Fin n) F}
  {κ : Replace.Packet F} {μ : Fin n → Prop}
  {α : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ} {r₀ : Bool}
  {T : FamilyOut F (Fin n)} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {m : Mem Bool} {Z : List (Fin n)} {D : Postorder.Split.Table} {p₀ : Mem ℕ}
  {ι : Type*} {S : ι → ℝ} {δ : ℝ}

open NR53.Repair.Actual.Observed NR53.Phys.Reader
variable {vs : Fast.Ranges} {o : ℕ} {p : Mouth.Scale} {cap : Fin n → ℕ}
  {g : Mem ℕ} {sel : Mem Bool} {f : ℕ → Prop}

open NR15.Root.High.Logbook

open NR15.Filtered NR15.Radius NR15.Ruler NR15.Fathom
variable {file₀ : Refill.File F} {r₁ : ℕ} {sel₀ : Mem Bool}
local notation "Q₀" => Old.route (id : Fin n → Fin n) file₀ (Middle.silent F n)


def ident (F : Type) [Field F] : Sparse.Diagonal F := fun _ => (0,1,0)

def orient (e : Bool) (p : Log.Pair F) : Log.Ledger F :=
  if e then (p,Log.blank F) else (Log.blank F,p)

def act (n d : ℕ) (e : Bool) (p : Log.Pair F) :=
  Transmit.revise d n (ident F) (orient e p)

theorem line (i : Fin n) : Line (ident F) (1 : Matrix (Fin n) (Fin n) F) i := by
  refine ⟨(0 : Fin n),rfl,?_⟩
  intro k
  simp [ident,Matrix.one_apply,NR53.Skew.axis,Pi.single_apply,eq_comm]

theorem apply_log {p : Log.Pair F} {U : Grid F × Grid F}
    (v : Log.Traces d A p) (h : IsUnit A) (u : Handoff.Twin d n K U) (e : Bool) :
    Handoff.Twin d n (Repair.transport (drive e A) K) (act n d e p U) := by
  have b : Transmit.Block d (1 : Matrix (Fin n) (Fin n) F) := by simp [Transmit.Block]
  cases e
  · have w : Transmit.Middle d (ident F) (Log.blank F,p) 1 A 1 :=
      ⟨Log.Traces.trivial,v,isUnit_one,h,line,b⟩
    simpa only [act,orient,Transmit.center,mul_one,drive,Bool.false_eq_true,ite_false] using w.apply u
  have w : Transmit.Middle d (ident F) (p,Log.blank F) A 1 1 :=
    ⟨v,Log.Traces.trivial,h,isUnit_one,line,b⟩
  simpa only [act,orient,Transmit.center,mul_one,one_mul,inv_one,drive,ite_true] using w.apply u


end NR15.Rudder
