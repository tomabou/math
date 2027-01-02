import NR15.Roll.Support

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Nested.Returning

open Matrix Finset Module Skew Branched
open Wedge.Recover Ledger Ledger.Masks Ledger.Masks.Palette Ledger.Columns
open scoped symmDiff
variable {V F : Type} [Field F] [DecidableEq F] [Fintype V] [DecidableEq V] {n : ℕ}
variable {r₀ : Bool} {g : V}
  {B : Base V n} {D D' : V → Act F n} {θ ρ φ : Fin n → Fin n} {π₀ π χ τ π₁ χ₂ p₂ s₂ : Fin n → ℤ}
  {l : ℤ} {j₀ i₀ : Fin n} {H M N K : Form F (Fin n → F)}
  {Γ : V → Upper (Fin n)} {U : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)} {P : V → Tagged F (Fin n) (Fin n)}
  {l₀ l₁ : List V} {S₀ S₁ : Finset V}
  {c d a₁ a₂ : Upper (Fin n)} {β : Spin.Structure (Fin n)}
  {Q Q' : FamilyOut F (Fin n)}
  {A₀ A₁ G₀ G₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {R T : Ext F (Fin n → F) →ₗ[F] F}
  {X Y W : List (Fin n)}
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
local notation "Test" => Ext F (Fin n → F) →ₗ[F] F

variable {O : V → FamilyOut F (Fin n)} {k : ℕ} {δ : ℤ} {η : Fin n → ℤ}
  {f : Fin n → Fin n → Prop} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r p h : ℕ} {J V₀ : Selection p} {S S' : Selection r} {a : Layout p S n} 
  {A : Mat F r p} {w : Fin p → ℤ} {L : Prices r h}


open Replace.Adaptive
open scoped Classical
variable {Δ : Finset (Fin n)} {y : Ext F (Fin n → F)}


variable {n₀ : Notice F} {x₁ : Agenda.Files} {base : V → ℕ} {ω κ : Replace.Packet F}
  {f j : Mem Bool} {σ : Fin n → Bool} {c₀ c₁ : Call F} {x' y' : Grid F}
  {u : ℕ} {Z₀ : List (Fin n)} {H₀ : Form F (Fin n → F)}


open NR15.Root.Mid NR53.Branched.UpperFile Circuit
open Phys.Reader.Collect.Balance
open Postorder.Split
variable {r₁ r₂ : Fin n → Fin n} {b : Folio F} {i₀ : Refill.Repoint.Input}
  {board old : Flip.Board F} {M₁ N₁ : Mem (Front.Pile F)}
  {rol : ℕ → Grid F → Grid F} {s₀ : Fin n → Bool}

local notation "emb" => (Function.Embedding.refl (Fin n))
open Elim Crop Circuit NR53.Repair.Actual.Retie
variable {C P₀ : Matrix (Fin n) (Fin n) F} {T₀ : (Fin n → F) →ₗ[F] (Fin n → F)} {d₀ : Desk F}


variable {a₁' : Spin.Structure (Fin n)} {A : Matrix (Fin n) (Fin n) F} {o t : ℕ}
  {ξ ζ : Fin n → ℤ} {tag₀ : Spin.Archive F (Fin n)}
local notation "watch" => Spin.Probe tag₀ ξ ζ A

theorem tip_out (v : Spin.Kept (watch) r₀ o a₁' π π₀ χ Q A₀)
    (a : o ≤ t) (z : t < o+a₁'.nodes) (e : ¬ tag₀.zone t j₀) :
    tag₀.past t j₀ = 0 := by
  induction v with
  | void | pair => simp [Structure.nodes] at z;omega
  | @merge o α β _ _ _ _ _ _ _ _ _ _ x y =>
    rw [Structure.nodes,← Nat.add_assoc] at z
    rcases lt_or_ge t (o+α.nodes) with h|h
    · exact x a h
    exact y h z
  | @raise o α π p s P₀ A₀ l j v h A d pos u y leg off cross small range valid req ih =>
    rw [Structure.nodes,← Nat.add_assoc] at z
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ z) with e₁|e₁
    · subst t
      have c := (d.clean.built.confined.join (isolated (h:=h) u off small))
      rw [req.tip]
      exact c.remote.column (fun m => e ((req.old.area _).mpr (m.elim id id))) (.inl u)
    exact ih a e₁
  | adjust _ _ _ ih => exact ih a z

theorem tip_upper (v : Upper.Kept (watch) r₀ o c ρ π π₀ χ Q A₀)
    (a : o ≤ t) (z : t < o+c.nodes) (e : ¬ tag₀.zone t j₀) :
    tag₀.past t j₀ = 0 := by
  induction v with
  | real g => exact tip_out g a z e
  | cut => simp [Upper.nodes] at z;omega
  | @merge o α β _ _ _ _ _ _ _ _ _ _ _ x y =>
    rw [Upper.nodes,← Nat.add_assoc] at z
    rcases lt_or_ge t (o+α.nodes) with h|h
    · exact x a h
    exact y h z
  | @raise o α ρ π p s P₀ A₀ l j v h A d pos u y leg off cross small range valid req ih =>
    rw [Upper.nodes,← Nat.add_assoc] at z
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ z) with e₁|e₁
    · subst t
      have c := (d.clean.build.confined.join (isolated (h:=h) u off small))
      rw [req.tip]
      exact c.remote.column (fun m => e ((req.old.area _).mpr (m.elim id id))) (.inl u)
    exact ih a e₁
  | adjust _ _ _ ih => exact ih a z

theorem archive_out (v : Columns.Carries tag₀ 0 c) (z : t < c.nodes) (e : ¬ tag₀.zone t j₀) :
    tag₀.past t j₀ = 0 := by
  obtain ⟨r,ρ,π,p,s,P,A,b⟩ := v
  have f : FitsInside c.full A (Spin.physical (form A)) := fun _ _ _ => rfl
  have a := (b.observe (π':=π) (s':=s) (fun _ _ => ⟨rfl,rfl⟩) f
    (fun x => ⟨x,fun _ => rfl⟩) (confined_id _ ∅) (Set.empty_disjoint _) tag₀.first).1
  exact tip_upper a (Nat.zero_le _) (by simpa using z) e


end NR53.Wedge.Spin.Deferred.Nested.Returning
