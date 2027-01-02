import NR15.Root.CarrierLoop

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Carrier
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
open Vault Wires
variable {X F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {l m n j k a : ℕ} {s : Stack} {T : Finset ℕ}
    {A B : Mem F} {y : Wires.Result F} {v : Wires.Schedule F}
variable {S U Q : Finset I} {e : I → ℕ} {χ : I → Bool}
    {W : Flag.Sequence I F} {h : I → I} {K : Matrix I I F}
    {α : Bool} {f g : I → F} {ρ : I → ℕ} {Z : ℕ}
variable {U₀ V₀ : Grid F} {q p : ℕ} {d : Port.Factors F}
variable {C : Mem (ℕ × Wires.Result F)} {h₀ : ℕ → Finset I → Prop} {r t : ℕ}

abbrev Notes (F : Type) := (ℕ × Book F) × Grid F × Grid F

structure Ready (e : I → ℕ) (χ : I → Bool) (m Z : ℕ) (h : ℕ → Finset I → Prop)
    (d : Port.Factors F) (z : Notes F) (k p q : ℕ) : Prop where
  legal : Legal e χ m Z z.1.2 z.1.1 k p q
  base : Shown e χ m m h z.1.2 z.1.1 (Port.base d) z.2.1
  right : Shown e χ m (Port.width d) (control e m) z.1.2 z.1.1 (Port.right d) z.2.2

def append (m t : ℕ) (s : Stack) (z : Notes F) (a : ℕ) (y : Wires.Result F) : Notes F :=
  ((z.1.1+1,store z.1.2 z.1.1 (a,y)),sweep y a m s z.2.1,spread y a t z.2.2)

variable {z : Notes F}
variable (u : Ready e χ m Z h₀ d z k p q)
include u

theorem Ready.slide (x : k ≤ n) : Ready e χ m Z h₀ d z n p q :=
  ⟨.slide u.legal x,u.base,u.right⟩

theorem Ready.append (x : k ≤ a) (f : Feeds e χ S W y) (b : Sized χ S y Z)
    (bs : Base e χ m s (Port.base d) h₀) :
    Ready e χ m Z h₀ d (Carrier.append m (Port.width d) s z a y)
      (a+len y) (p+S.card) (q+(dark χ S).card) := by
  let C := store z.1.2 z.1.1 (a,y)
  have r : C z.1.1 = (a,y) := store_same .. 
  have l : ∀ i < z.1.1, C i = z.1.2 i := fun i v => store_other _ _ v.ne
  have v := (u.legal.slide x).move l
  exact ⟨v.add r f b,v.sweep r f bs (u.base.move l),v.spread r (u.right.move l)⟩

omit u in
theorem added : Held (append m t s z a y).1.2 (append m t s z a y).1.1 a y :=
  ⟨z.1.1,Nat.lt_succ_self _,store_same ..⟩

omit u in
theorem kept {b : ℕ} {y₀ : Wires.Result F} (p : Held z.1.2 z.1.1 b y₀) :
    Held (append m t s z a y).1.2 (append m t s z a y).1.1 b y₀ := by
  obtain ⟨i,v,w⟩ := p
  exact ⟨i,Nat.lt_succ_of_lt v,(store_other _ _ v.ne).trans w⟩

end NR15.Root.Carrier
