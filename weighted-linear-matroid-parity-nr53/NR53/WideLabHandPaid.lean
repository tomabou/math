import NR53.WideLabHandRates

/-! Perform all four simultaneous steps within the D.7 budget, including reading and rebuilding the old basis program. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred
open Matrix Finset Module Skew
open scoped Classical
namespace Ledger
variable {F : Type} [Field F] [DecidableEq F]
  {n m : ℕ} {L S : Set (Fin n)} {p s : Fin n → ℤ} {a b i j : Fin n}
  {M : (Fin n → F) ≃ₗ[F] (Fin n → F)}
  {A Z : Form F (Fin n → F)} {G : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r t ℓ : ℕ} {l : ℤ} {u : Ids}
  {Y X : Type} {J : Type*} {T : J → ℝ}
open Branched
variable {α : Addresses} {e : Fin m ↪ Fin n} {f : Fin t ↪ Fin m} {σ : Fin m → Bool}
variable {o : Order F} {v : Log F} {w : J → Order F}
variable {V : Type} [Fintype V] {g : V} {b₀ : ℕ}
variable {B : Base V n} {D : V → Act F n} {k : ℕ}
open Crop
variable {c : Upper (Fin m)} {β : Spin.Structure (Fin m)}
  {ρ φ ψ : Fin m → Fin m} {π χ τ χ₁ : Fin m → ℤ} {H : Form F (Fin m → F)}
  {c' : Upper (Fin t)} {ρ' : Fin t → Fin t} {π' χ' : Fin t → ℤ}
variable {D' : V → Act F n} {Z₀ W : List (Fin m)}
variable {i₀ j₀ a₀ b₀ : Fin m} {d₁ : Act F n} {d₂ : Act F m}
open Wedge.Recover
variable [DecidableEq V]
variable {p₁ : ℕ} {τ₀ : Fin n → Fin p₁ → Prop} {P : V → Tagged F (Fin n) (Fin p₁)}
  {π₀ : Fin n → ℤ} {γ : V → Spin.Structure (Fin n)}
  {U : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {Γ : V → Spin.Structure (Fin m)}
  {U₀ : V → Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)}
  {δ₀ : V → Act F m} {j₁ : V → Fin m}
local notation "Op" => Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)

variable {r₀ : Bool} {a₁ : Upper (Fin m)} {l₀ l₁ : List V} {I₀ I₁ : Set V}
  {Q Q' : FamilyOut F (Fin m)}
  {A₀ A₁ G₀ G₁ : Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)}
variable {a₂ : Spin.Structure (Fin m)} {S₀ S₁ : Finset V}
  {π₁ χ₂ p₂ s₂ : Fin m → ℤ}
variable {z : Shelved e B D P τ₀ π₀ γ U j₁ δ₀ Γ U₀}

open Branched.Rescan.Period Front Phys Phys.Bands.Level Packing Recovery
open NR53.Wedge.Spin.Deferred.Blocks
variable {x₀ : Window F} {X₀ : J → Window F}

variable {d : Desk F} {w₀ : J → Desk F}

variable {stack : IndexStack F} {R : Region} {ν : V → R.H} {d₀ : V → ℕ}
  {x : Cabinet F} {C : Matrix (Fin n) (Fin n) F}
  {root : Fin n → Fin n} {D₀ H₀ : ℕ}

open Circuit
variable {o₁ : Bool} {board : Flip.Board F} {i₁ j₂ : ℕ}
open Elim
variable {M₀ : Form F (Fin (span n) → F)} {y₁ y₂ : Fin (span n)}
open Branched.Rescan.Period.Hidden
variable {δ : ℝ} {X₁ : Type} [Fintype X₁] {τ₁ : Reprice.Task X₁ n}
  {W₀ : Fin n → Fin n → F} {M₁ : (Fin n → F) →ₗ[F] (Fin n → F)}
  {E₁ : (Fin n → F) ≃ₗ[F] (Fin n → F)} {board₀ : Flip.Board F}
open Repair.Actual
variable {N η : ℕ} {n₀ r₂ η₀ N₀ : J → ℕ} {u₂ : J → Tables}
  {x₂ : J → Cabinet F} {b₂ : J → Flip.Board F} {d₂ : J → Desk F} {a₃ : Tables}

theorem paid_extracts (e : 0 < δ)
    (q : ∀ i, Hidden.Ticket (n₀ i) (r₂ i) (η₀ i) (N₀ i) (x₂ i) (u₂ i) (b₂ i)) :
    Paid F (fun i => (Uncut.thin (x₂ i),u₂ i,b₂ i))
      (fun i => extracts (n₀ i) (r₂ i) (raw (n₀ i) (x₂ i) (u₂ i)))
      (fun i => Hidden.reserve δ (η₀ i ^ 12) (N₀ i)) := by
  let I := fun i => (Uncut.thin (x₂ i),u₂ i,b₂ i)
  let Λ := fun i => Hidden.reserve δ (η₀ i ^ 12) (N₀ i)
  have h := fun i => (q i).room.funding e
  have b : Budget Λ := fun i => (Reduce.Peel.area_ok (b₂ i)).1.trans (h i).load
  have a := Paid.input (F:=F) (a:=I) (T:=Λ)
  have r : Paid F I (fun i => Uncut.thin (Hidden.keep (u₂ i) (x₂ i))) Λ := by
    refine ((a.snd.fst.pair a.fst).seq (paid_keep _ b ?_)).congr (fun _ => thin_keep _ _)
    intro i
    change ((x₂ i).1.1.1.1.1.1 : ℝ) ≤ Λ i
    rw [(q i).length];exact (h i).n_le
  exact r.seq (paid_forward e (fun i => (q i).room.start) (fun i => (q i).room.setup) h)

theorem paid_released (e : 0 < δ) (t : δ ≤ 1/2)
    (q : ∀ i, Invoice (n₀ i) (r₂ i) (η₀ i) (N₀ i) (x₂ i) (u₂ i) (b₂ i) (d₂ i) δ) :
    Paid F (fun i => ((Uncut.thin (x₂ i),u₂ i,b₂ i),d₂ i))
      (fun i => released (n₀ i) (r₂ i) (x₂ i) (u₂ i) (b₂ i) (d₂ i))
      (fun i => entryFee δ (η₀ i) (N₀ i) 15) := by
  let I := fun i => ((Uncut.thin (x₂ i),u₂ i,b₂ i),d₂ i)
  let Λ := fun i => entryFee δ (η₀ i) (N₀ i) 15
  let a := Paid.input (F:=F) (a:=I) (T:=Λ)
  have b : ∀ i, headRate δ (n₀ i) (η₀ i) ≤ (10000000:ℕ)*Λ i := by
    intro i
    rw [Nat.cast_ofNat]
    exact bound_head e t (q i).ticket
  have m := a.fst.seq ((paid_extracts e (fun i => (q i).ticket)).grow
    (U:=Λ) 10000000000000000 (fun i => by
      rw [Nat.cast_ofNat]
      exact bound_hidden e t (q i).ticket.positive))
  have n : Paid F I n₀ Λ := a.fst.fst.fst.fst.fst.fst.fst.fst.congr
    (fun i => congrArg Prod.fst (q i).ticket.length)
  have u := a.snd.seq ((paid_front d₂ e (fun i => (q i).front)).grow 10000000 b)
  let c := fun i => drafted (n₀ i) (r₂ i) (raw (n₀ i) (x₂ i) (u₂ i)) (d₂ i)
  have y : Paid F I c Λ := (n.pair m.fst).pair (m.snd.pair u)
  have z := y.seq ((Hand.paid_output c e (fun i => (q i).hand)).grow 10000000 b)
  exact ((a.snd.pair a.fst.snd.snd).pair z).seq
    ((pay_decorate true _).grow 10000000 (fun i => (q i).print.trans (b i)))

end Ledger
end NR53.Wedge.Spin.Deferred
