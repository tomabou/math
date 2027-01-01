import FastLDMI.Audit.Sites.Pins
import FastLDMI.Audit.Sites.Terminal

/-!
Install evaluation and recovery procedures capturing the mask, partner
and explicit rows. Both the inner and outer masks are implemented by
the reversible edit loop. A pin lookup reads the marked slot in the
preinitialized local table. `pick` searches the current list.
-/

open Matrix Finset LDMI
namespace FastLDMI.Audit.Sites
open Arms Arms.Dag Arms.Coordinates

variable {V K : Type} [DecidableEq V] [Field K] {d : Axis V}
    {s u : Finset V} {h : V → V} {B : Matrix V V K} {f : V → K}
    {n k j m : ℕ}

open Arms.TJ Arms.TJ.Coat Arms.TJ.Shield
noncomputable section

variable [DecidableEq K] {M : Mask V} {bit : V → Bool} {D : Finset V}
    {xs : List V} {A : Site V K}

def pick (bit : V → Bool) (A : Site V K) : List V → Measured V
  | [] => ⟨A.pivot,steps [.read,.jump,.read]⟩
  | i::l =>
    let x := pick bit A l
    ⟨if bit i ∧ A.normal i ≠ 0 then i else x.result,
      x.time+steps [.read,.jump,.read,.read,.jump,.read,.read,.jump,.read,.jump]⟩

theorem pick_exact (b : ∀ i, bit i = true ↔ i ∈ D) (A : Site V K) (xs : List V) :
    pick bit A xs = Coat.choose D A xs := by
  induction xs with
  | nil => rfl
  | cons i l ih =>
    rw [pick,Coat.choose,ih]
    simp only [b]

def installPins (M : Mask V) (bit : V → Bool) (u : V → V)
    (A : Site V K) (xs : List V) (E : TF.Engine V K) :=
  let b := initialise E.width xs
  let y := enroll M bit u A xs E b.result xs
  (⟨y.result,b.time+y.time+steps [.read,.read,.jump,.read,.jump]⟩ : Measured (Pins V))

theorem installPins_exact (a : M.Shows A.zone) (b : ∀ i, bit i = true ↔ i ∈ D)
    (p : ∀ i ∈ xs, i ∈ A.zone) (u : V → V) (E : TF.Engine V K) :
    installPins M bit u A xs E = pinsRows xs D u A E := by
  simp only [installPins,initialise_exact,enroll_exact a b p,pinsRows]

def sleeve (M : Mask V) (bit : V → Bool) (u : V → V) (xs : List V)
    (f : (V → K) → ℕ → K → Measured K) (E : TF.Engine V K) : TF.Engine V K :=
  ⟨E.width,maskCall M bit u xs f E.eval,E.fetch⟩

omit [DecidableEq K] in
theorem sleeve_exact {u : V → V} (p : Test M bit u xs D)
    (f : (V → K) → ℕ → K → Measured K) (E : TF.Engine V K) :
    sleeve M bit u xs f E = wrapRows xs D f E := by
  rw [sleeve,maskCall_exact p]; rfl

def finishKeys (M : Mask V) (bit : V → Bool) (u : V → V)
    (A : Site V K) (xs : List V) (E : TF.Engine V K) (mask : ℕ → Bool) :
    Measured (Extended.Reply V K) :=
  let y := sleeve M bit u xs (Coat.skip mask) E
  let z := installPins M bit u A xs y
  let w := pick bit A xs
  let r := sleeve M (fun i => decide (i ∈ z.result.mask)) id xs (restore z.result) y
  ⟨⟨⟨r,w.result,z.result.label⟩,mask⟩,z.time+w.time+steps [
    .read,.read,.read,.write,.write,.write,.read,.write,.write,.write,
    .read,.jump,.read,.read,.write,.write,.read,.jump,.write,.write,
    .read,.write,.write,.write,.read,.write,.write,.write,.read,.read,
    .write,.write]⟩

theorem finishKeys_exact (a : M.Shows A.zone) (b : ∀ i, bit i = true ↔ i ∈ D)
    (p : ∀ i ∈ xs, i ∈ A.zone) (u : V → V) (E : TF.Engine V K) (mask : ℕ → Bool) :
    finishKeys M bit u A xs E mask = finishRows xs D u A E mask := by
  have y (S : Finset V) : Test M (fun i => decide (i ∈ S)) id xs S := by
    intro i x
    simp only [id_eq,a i,Bool.and_eq_true,decide_eq_true_eq,p i x,and_true]
  dsimp only [finishKeys]
  rw [sleeve_exact (mask_test a b p u),installPins_exact a b p,pick_exact b,sleeve_exact (y _)]
  rfl

end
end FastLDMI.Audit.Sites
