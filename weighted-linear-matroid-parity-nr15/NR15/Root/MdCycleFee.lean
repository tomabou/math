import NR15.Root.MdCycleRecords
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Nested.Cycle
open Matrix Finset Module Skew Branched
open Wedge.Recover Ledger Crop
open scoped symmDiff Classical
variable {V F : Type} [Field F] [DecidableEq F] [Fintype V] [DecidableEq V] {n : ℕ}
variable {r₀ : Bool} {g : V}
  {B B' : Base V n} {D D' : V → Act F n} {θ ρ φ : Fin n → Fin n} {π₀ π χ τ π₁ χ₂ p₂ s₂ : Fin n → ℤ}
  {l : ℤ} {i j a₀ b₀ : Fin n} {H M N K : Form F (Fin n → F)}
  {Γ Γ' : V → Upper (Fin n)} {U U' : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {P : V → Tagged F (Fin n) (Fin n)}
  {l₀ l₁ : List V} {S₀ S₁ : Finset V}
  {c d a₁ a₂ : Upper (Fin n)} {β β' : Spin.Structure (Fin n)}
  {Q Q' : FamilyOut F (Fin n)}
  {A₀ A₁ G₀ G₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {R T : Ext F (Fin n → F) →ₗ[F] F}
  {X Y W : List (Fin n)}
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
local notation "Test" => Ext F (Fin n → F) →ₗ[F] F
local notation "Iso" => (Fin n → F) ≃ₗ[F] (Fin n → F)

variable {O O' : V → FamilyOut F (Fin n)} {k : ℕ} {δ : ℤ} {η : Fin n → ℤ}
  {f : Fin n → Fin n → Prop} {E E' : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r p h : ℕ} {J V₀ : Selection p} {S S' : Selection r} {a : Layout p S n} 
  {A : Mat F r p} {w₀ : Fin p → ℤ} {L : Prices r h}
  {e e' : Fin n ≃ Fin n} {v w : Act F n} {X₀ : Set (Fin n)}
local notation "emb" => (Function.Embedding.refl (Fin n))
local notation "incl₀" => (incl F e.toEmbedding)

open NR53.Branched.Rescan.Period
variable {z₁ w₁ : Mem ℕ} {u : Ids} {p₀ : Mem ℤ}
    {v₀ : Leaf F} {r₁ : Ledger.Palette} {d₁ : Binder F}
    {ι : Type*} {Λ : ι → ℝ}


abbrev Receipt (F : Type) := ℕ × Mem ℕ × Mem ℕ × Binder F

namespace Receipt
variable (x : Receipt F)

def core : LogWire F := (x.1,x.2.1,x.2.2.1,x.2.2.2.1)
def run := book x.1 x.2.1 x.2.2.1 x.2.2.2
def own (j : ℕ) := owner x.1 x.2.1 x.2.2.1 x.2.2.2 j

theorem fixed_own : Fixed F (fun p : Receipt F × ℕ => own p.1 p.2) := by
  let v := Fixed.var (X:=Receipt F × ℕ) (F:=F)
  let d := v.fst.snd.snd.snd
  let t := d.snd.snd.snd.snd
  let k := t.snd.fst.get (v.fst.snd.fst.get v.snd)
  let b := (k.lt d.fst.fst.fst).both (t.snd.snd.snd.snd.snd.snd.snd.fst.get k)
  exact b.branch (v.fst.snd.snd.fst.get k) v.fst.fst

theorem paid (w : ι → Receipt F) (h : Budget Λ)
    (p : ∀ i, Cost (core (w i)) (Λ i)) :
    Paid F w (fun i => run (w i)) Λ := by
  let a := Fixed.var (X:=Receipt F) (F:=F)
  have u : Fixed F (@core F) :=
    a.fst.pair (a.snd.fst.pair (a.snd.snd.fst.pair a.snd.snd.snd.fst))
  have o := a.fst.payTab (.num 0) fixed_own w h (fun i => (p i).len)
  have g := (u.paid w h).seq (pay_log _ h p)
  let v := Paid.input (F:=F) (a:=w) (T:=Λ)
  let d := v.snd.snd.snd.snd
  let t := d.snd.snd.snd
  let s := t.snd.snd.snd.snd.snd.snd
  have yes := (Fixed.bit (F:=F) true).empty.paid w h
  have t' := t.fst.pair (o.pair (t.snd.snd.fst.pair (t.snd.snd.snd.fst.pair
    (t.snd.snd.snd.snd.fst.pair (t.snd.snd.snd.snd.snd.fst.pair
      (s.fst.pair (yes.pair s.snd.snd)))))))
  exact g.pair (d.fst.pair (d.snd.fst.pair (d.snd.snd.fst.pair t')))
end Receipt

theorem Cost.mono {x : LogWire F} {a b : ℝ} (v : Cost x a) (g : a ≤ b) :
    Cost x b := ⟨v.len.trans g,v.roots.trans g,v.shade.trans g,v.all.trans g⟩
end NR53.Wedge.Spin.Deferred.Nested.Cycle
