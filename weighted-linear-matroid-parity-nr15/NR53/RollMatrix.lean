import NR53.RollLayer
import NR53.Bundle

/-! Raw output routines. Rows are ordered by the original chart,
then by the outer and private rows of each new pair. -/
set_option autoImplicit false
namespace NR53.Phys.Roll
open Matrix Finset Skew Skew.Hubs Front
variable {F : Type} [Field F] {n : ℕ}
variable {V : Type} {r p : ℕ} {A : Mat F r p} {w : Fin p → ℤ} {J : Selection p}
    {f : File F} {Z : Table F p f.1 V} {loc : V → Addr}
open Phase
variable {m : Mem ℕ} {a : Fin p × Bool ≃ Fin n} {g : ↥J × Bool ≃ Fin r}

abbrev Format (F : Type) := (ℕ × ℕ) × Mem ℕ × File F

def axisId (m : Mem ℕ) (k : ℕ) := 2*m (k/2) + k%2
def unit (F : Type) [Field F] (i j : ℕ) : F := if i = j then 1 else 0

def cell (r p : ℕ) (m : Mem ℕ) (f : File F) (i k : ℕ) (v : F) : F :=
  let q := if i < r+f.1 then v else 0
  if k/2 < p then if axisId m k < r then unit F i (axisId m k) else q
  else if k%2 = 1 then unit F i (r+f.1+(k/2-p)) else q

structure Order (J : Selection p) (r : ℕ) (m : Mem ℕ) (a : Fin p × Bool ≃ Fin n) : Prop where
  ids : ∀ i : Fin p, ∀ b : Bool, 2*m i.val + leg b = (a (i,b)).val
  front : ∀ i : Fin p, ∀ b : Bool, (a (i,b)).val < r ↔ i ∈ J
  full : 2*J.card = r

def Lines (g : ↥J × Bool ≃ Fin r) (a : Fin p × Bool ≃ Fin n) :=
  ∀ i b, (g (i,b)).val = (a (i.val,b)).val

theorem Order.lines (q : Order J r m a) : ∃ g : ↥J × Bool ≃ Fin r, Lines g a := by
  let g : ↥J × Bool → Fin r := fun i => ⟨(a (i.1.val,i.2)).val,(q.front _ _).mpr i.1.property⟩
  have h : Function.Bijective g := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_,by simp [Fintype.card_prod,mul_comm _ 2,q.full]⟩
    rintro ⟨i,b⟩ ⟨j,d⟩ e
    obtain ⟨t,u⟩ := Prod.mk.inj (a.injective
      (show a (i.val,b) = a (j.val,d) from Fin.ext (congrArg (@Fin.val r) e)))
    exact Prod.ext (Subtype.ext t) u
  exact ⟨Equiv.ofBijective g h,fun _ _ => rfl⟩

end NR53.Phys.Roll
