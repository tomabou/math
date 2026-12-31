import NR53.PoolSides
import NR53.RecoverPrescribed

/-! The fixed singleton coordinates are separate from all variable sites. Substitution therefore recovers a real witness for exactly the requested set at the root. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Substitute
open Matrix Finset Skew Wedge Wedge.Recover
variable {F Y : Type} [Field F]
namespace Pool
variable {x : Pool F} {j N : ℕ} {z v : Mem F} {d : F}
variable {V H : Type} [DecidableEq V]
namespace Channels
variable {c : Channels F Y V N} {u : V → Bundle F Y}

section

def fixedRoot (c : Channels F Y V N) (Z : Finset (Fin N)) :
    Meaning F Y V (Main Z V) (Body F (Fin N) V) where
  site := ⟨fun i => .inr (i,true),by intro i j; simp⟩
  actual := c.correct
  vector u := seats Z (scalar u) (c.vec u)

variable {Z : Finset (Fin N)}

theorem at_variable [Fintype V] {i : V} (t : c.correct i (u i)) (U : Mem (Body F (Fin N) V))
    (r : c.p (c.pin i)+c.price i=0 ∧ c.s (c.pin i)+c.side i=0 →
      U j = token F (Fin N) i) :
    (c.fixedRoot Z).vector u ((c.fixedRoot Z).site i) =
      (u i).1 • U j + inject (atN N (u i).2.1) :=
  outside t U r

variable [Fintype V] [DecidableEq F] {r : Pool F} {E : Grid F}
  {y t : Y} {g f : Child F Y} {o : Results F Y} {Q : H → FamilyOut F (Fin N)}
  {a : V → H} {A : Form F (Fin N → F)}

end

/-! Read the signed price and imbalance of the returned real support. The child family may be restricted to the actual payload, so the exposure bound alone is used. -/
section
variable {Z : Finset (Fin N)}
variable [Fintype V] [DecidableEq F] {r : Pool F} {E : Grid F}
  {y t : Y} {g f : Child F Y} {o : Results F Y} {Q : H → FamilyOut F (Fin N)}
  {a : V → H} {A B : Form F (Fin N → F)} {S : Set H}
  {p s : Fin N → ℤ}

def Priced (Q : H → FamilyOut F (Fin N)) (S : Set H)
    (p s : Fin N → ℤ) :=
  ∀ k ∈ S, ∀ u b x y, Q k u b x y → Exposure p s u b x y

omit [DecidableEq F] in
theorem Priced.bound (p₀ : Priced Q S p s) {w b : ℤ} {x y : Ext F (Fin N → F)}
    (q : Join Q S w b x y) : Exposure p s w b x y := by
  induction q with
  | empty => exact .nil
  | take u e _ ih =>
    exact (p₀ _ u _ _ _ _ e).product (ih (fun k r => p₀ k r.1))

end

end Channels
end Pool

end NR53.Substitute
