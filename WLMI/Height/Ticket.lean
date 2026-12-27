import WLMI.Height.Decode
import WLMI.Extension.Eisenstein

/-!
# Specialization to every rational extension ticket

This connects the concrete adjusted integer coefficients, their irreducibility,
the power basis, and the table bound. It requires no successful sampling event.
-/
noncomputable section
namespace WLMI.Height.Ticket
open WLMI.Uniform Matrix
variable {n b : ℕ} (c : Fin (n+1) → ℕ)

local instance ticketIrred : Fact (Irreducible (Equation.rational c)) :=
  ⟨Equation.irreducible c (Nat.succ_pos n)⟩

abbrev FieldOf := AdjoinRoot (Equation.rational c)

local instance ticketChar : CharZero (FieldOf c) :=
  charZero_of_injective_algebraMap (algebraMap ℚ (FieldOf c)).injective

abbrev root := AdjoinRoot.root (Equation.rational c)
def coeff (i : Fin (n+1)) := 4*(c i : ℤ)+2

theorem relation : root c ^ (n+1) = value (root c) (coeff c) := by
  obtain ⟨B,hB,hr⟩ := Equation.has_basis c (Nat.succ_pos n)
  change AdjoinRoot.root (Equation.rational c) ^ (n+1) = _
  rw [hr]
  unfold value
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [hB, Rat.smul_def]
  simp [adjust,coeff,root]

theorem unique : UniqueCoords n (root c) := by
  obtain ⟨B,hB,_⟩ := Equation.has_basis c (Nat.succ_pos n)
  have hf : (fun j : Fin (n+1) => root c ^ (j:ℕ)) = B := funext (fun j => (hB j).symm)
  apply unique_of_independent
  rw [hf]
  exact B.linearIndependent

variable (hc : ∀ i, c i < 2^(3*(n+1)))

def gauge (hc : ∀ i, c i < 2^(3*(n+1))) : Gauge (FieldOf c) :=
  powerGauge (c:=coeff c) (H:=3*(n+1)+2)
    (fun i => Equation.adjusted_bound (c i) (hc i)) (relation c)

theorem loss : (gauge c hc).loss = n*(3*(n+1)+2+1)+(n+1) := rfl

/-- Every short table in the actual adjusted field has uniformly short rational
coordinates, including a common rational denominator for the entire table. -/
theorem decode {ι α : Type} {A : Matrix ι α (FieldOf c)}
    (h : Table (gauge c hc) A b) {T : Matrix (Fin (n+1)) (ι × α) ℚ}
    (ht : ∀ i e, evalRat (root c) (T.col (i,e)) = A i e) :
    Entries T ((n+1)*(b+n*(3*(n+1)+2+1)+(n+1))) :=
  Table.decode (c:=coeff c) (H:=3*(n+1)+2) (fun j => Equation.adjusted_bound (c j) (hc j))
    (relation c) (unique c) h ht

end WLMI.Height.Ticket
end
