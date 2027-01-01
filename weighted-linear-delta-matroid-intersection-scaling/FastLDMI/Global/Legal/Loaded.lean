import FastLDMI.Global.Legal.Digit
import FastLDMI.Numeric.Entry

/-! # Interfaces at the two clean boundaries of a digit -/

open Finset LDMI Sum
namespace FastLDMI.Numeric.Entry.StorageOps
open Code Scaling Dispatch

noncomputable section
variable {X K : Type} {m i : ℕ} [Field K]
    {C : StorageOps m i K X} {E : ChartEngine m i K X}
    {P : Dynamic.Cache (width m i) m X}
    {u α build extract query f : ℕ} {S : Seed m i K} {b : Fin i → ℤ}
    {F : Finset (Fin i) → Prop} {g : ℤ}

structure Licensed (C : StorageOps m i K X) (E : ChartEngine m i K X)
    (P : Dynamic.Cache (width m i) m X) (u α build extract query : ℕ) : Prop where
  det : C.Determinate
  engine : Deterministic E.op
  dimensions : E.Dimensions
  mount : ∀ {S : Seed m i K} {b : Fin i → ℤ} {F g},
    S.Cert F (marked b (fun _ => Driver.reset E.n)) g → (∃ s, F s) →
    let l := Driver.reset E.n
    let c := marked b (fun _ => l)
    ∃ x, Task.Under C.mount (S,l,c) x build ∧
      E.views.face x = S.face l c ∧ E.views.ok S.tree x ∧
      P.clear ⟨S.tree,x⟩ ∧ P.height ⟨S.tree,x⟩ = 0 ∧
      E.Access S.mat b P u (α*E.n*E.data.M)
  forest : ∀ {A : Matrix m i K} {b y}, E.FinishedDigit A b y → P.clear y →
    ∃ Q, Task.Under C.forest y.raw Q extract ∧ Q.Represents (E.face y)
  read : ∀ {A : Matrix m i K} {b y}, E.FinishedDigit A b y → P.clear y →
    ∃ bits, Task.Under C.read y.raw bits query ∧ Scaling.support bits = (E.face y).origin

structure Loaded (E : ChartEngine m i K X) (P : Dynamic.Cache (width m i) m X)
    (F : Finset (Fin i) → Prop) (A : Matrix m i K) (b : Fin i → ℤ)
    (x : ChartNode m i X) (u α : ℕ) : Prop where
  family : Complete A = F
  good : E.Good x A b
  reset : E.Reset x
  fresh : P.clear x
  zero : P.height x = 0
  active : E.Access A b P u (α*E.n*E.data.M)

def Saved (E : ChartEngine m i K X) (P : Dynamic.Cache (width m i) m X)
    (F : Finset (Fin i) → Prop) (b : Fin i → ℤ) (s : Answer i (ChartNode m i X)) :=
  Entries.Stored E F b s ∧ P.clear s.2

end
end FastLDMI.Numeric.Entry.StorageOps
