import NR53.RackStore
import NR53.RackCosts

/-! Initializing all memberships once from a label array costs linear time, with no prebuilt enumeration. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve.Strand
open Front OrderTree Splice Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k i j s t l : ℕ} {d : Ids}
variable {H : ℕ} {a : Strip F} {b : Fin n → Fin n} {l₁ : Union.Links}
open Skew.Hubs.Strand

variable {Y : Type} {r : I → X} {A : I → Strip F} {D : I → Ids}
  {K : I → ℕ} {V : I → Links} {L : I → Union.Links} {U : I → ℝ}
  {B : I → Mem ℕ} {C : I → Mem ℕ} {Z : I → Display F}

open Front.Look Scope Reserve.Panel
variable {G : I → Front.Data F} {P : I → Tablet F} {W : I → ℕ}
  {Q : I → Front.Card F} {J : I → ℕ} {Ω : I → Scope.Plate F}
open NR53.OrderTree.Log.Renew
variable {p : Cue.Pool} {q : I → Cue.Pool} {S : I → Surface F} {m₀ n₀ : I → ℕ}

variable {M : I → Splice.Manual F} {V₀ : I → Mem Recall.Label} {A₀ : I → Reserve.Header}
  {W₀ : I → Bool}
variable {file : Reserve.Shelf} {loc : Mem ℕ} {u v t₁ K₀ K₁ : ℕ} {Q₀ : Reserve.Index}
open Reserve.Bundle Classical
variable {T₀ : I → Register} {R₀ : I → ℕ → ℕ} {p₀ : Register} {p₁ : Mem ℕ} {k₀ : ℕ}

def serial (n : ℕ) : Ids := (n,tab 0 n id)

theorem serial_occurs (n j : ℕ) : Reserve.occurs (serial n) j ↔ j < n := by
  constructor
  · rintro ⟨i,b,y⟩
    change tab 0 n id i = j at y
    change i < n at b
    rw [tab_in _ _ b] at y
    exact (show i = j from y) ▸ (show i < n from b)
  intro h
  exact ⟨j,h,tab_in _ _ h⟩

theorem paid_serial {n : I → ℕ} (h : Budget T) (g : ∀ i, (n i:ℝ) ≤ T i) :
    Paid F n (fun i => serial (n i)) T :=
  Paid.input.pair (Fixed.var.payTab (.num 0) Fixed.right _ h g)

def initRegister (n : ℕ) (a : Mem ℕ) := updates true blankRegister a (serial n)

theorem init_hit (n : ℕ) (a : Mem ℕ) (k j : ℕ) :
    hit ((initRegister n a).1 k) j ↔ j < n ∧ a j = k := by
  rw [initRegister,blank_editable.updates_hit,serial_occurs]
  simp [blankRegister,Reserve.base,Reserve.blank,hit]

theorem paid_initRegister (a : Paid F r B T) (k : Paid F r K T) (h : Budget T)
    (b : ∀ i, (K i:ℝ) ≤ T i) :
    Paid F r (fun i => initRegister (K i) (B i)) T := by
  apply (a.pair k).seq
  have e := paid_serial (F:=F) h b
  apply paid_updates (R₀:=B) (D:=fun i => serial (K i)) (U:=fun _ => 1)
    true (fixed_blankRegister.paid _ h) (Paid.input.snd.seq e) h (fun _ => le_rfl)
    (fun i => by rw [mul_one];exact b i)
  exact (Fixed.left.fst.get Fixed.right).paid _ (fun _ => le_rfl)

end NR53.Reserve.Strand
