import Rank2.Synth.Language
import Rank2.Internal.AuditInput

/-! A uniform enumeration of all input entries. -/
set_option autoImplicit false
namespace Rank2.Synth
open Audit

def size (n p m : ℕ) : ℕ := n*p + (m*(n*2) + m*(2*p))

def coords (n p m : ℕ) : Address n p m ≃ Fin (size n p m) :=
  (Equiv.sumCongr finProdFinEquiv
    ((Equiv.sumCongr
      ((Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv)
      ((Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv)).trans
        finSumFinEquiv)).trans finSumFinEquiv

def table {α : Type} (n p m : ℕ) (x : ℕ → α) : Data n p m α :=
  (fun i j => x (coords n p m (.inl (i,j))).val,
   fun k i s => x (coords n p m (.inr (.inl (k,i,s)))).val,
   fun k s j => x (coords n p m (.inr (.inr (k,s,j)))).val)

theorem lookup {α : Type} (n p m : ℕ) (x : ℕ → α) (u : Address n p m) :
    readEntry (table n p m x) u = x (coords n p m u).val := by
  rcases u with ⟨i,j⟩|⟨k,i,s⟩|⟨k,s,j⟩ <;> rfl

def entriesOf {α : Type} {n p m : ℕ} (a : Data n p m α) (f : α) (i : ℕ) : α :=
  if h : i < size n p m then readEntry a ((coords n p m).symm ⟨i,h⟩) else f

theorem recover {α : Type} {n p m : ℕ} (a : Data n p m α) (f : α) :
    table n p m (entriesOf a f) = a := by
  simp [table,entriesOf,readEntry]

end Rank2.Synth
