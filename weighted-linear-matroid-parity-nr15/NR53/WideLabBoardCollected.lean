import NR53.WideLabBoardRecover

/-! With no prescribed hidden exchange, the transcript recovers a real closed support, the shifted dictionary and its actual arrays. -/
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
variable {mask : Mem Bool} {x₁ : Desk F × Flip.Board F}
  {G₂ : Form F (Fin (span n) → F)} {σ' : Fin (span n) → Bool}
  {u₃ : Fin (span n)} {X₂ : List (Fin (span n))}
  {K₁ : Form F (Fin m → F)} {N η : ℕ} {n₀ r₂ η₀ N₀ : J → ℕ}
  {u₂ : J → Tables} {x₂ : J → Cabinet F} {b₂ : J → Flip.Board F}
  {d₂ : J → Desk F} {a₃ : Tables} {mask₂ : J → Mem Bool}
open Substitute Substitute.Pool
variable {r₃ : ℕ} {S₃ : NR53.Selection r₃} {τ₃ : Reprice.Task (Ordinary.Name p₁ S₃) n}
  {addr : Addr} {solver : Code F (Blocks.Task F) IDs}

set_option maxHeartbeats 2400000 in
theorem Shelved.recover [NeZero n] {c₁ : ℕ}
    (v : Shelved e B D P (Branched.ticket τ₃) π₀ γ U j₁ δ₀ Γ U₀)
    (w : Witness B x C (Recording.label τ₃) d₀ γ U)
    (recipe : Recipe B x C (Recording.label τ₃) s r p₁ D₀ H₀ stack d₀
      (Branched.ticket τ₃) R ν P)
    (m₁ : Matched x (Recording.label τ₃) s)
    (labels : Branched.Names (Branched.layout τ₃) addr)
    (old : Flip.Encodes board₀ C (rowBits n r))
    (f : Hidden.Ticket n r η N x (tables n r D₀ H₀ x) board₀)
    (past : d.2 = prior r p₁ x stack (tables n r D₀ H₀ x))
    (a : Upper.Build r₀ c ρ π τ (signs σ) Q A₀)
    (g : Synced e B D c ρ π (signs σ)) (t : CutList l₀)
    (x' : c.uniform (signs σ)) (y : ∀ g, (γ g).uniform B.side)
    (leg : Legal τ (signs σ) H)
    (h₀ : Closing d e B D k σ (forestForm H A₀))
    (step : k+1 ≤ 64*η^12)
    (rank : tally σ + 4*Fintype.card V + 1 ≤ 16*η^12)
    (u : 0 < δ) (alg : UniformCover δ solver c₁) :
    let t := tables n r D₀ H₀ x
    let o := recoverBoards solver n r x t board₀ d addr
    let p := blend e c π₀ π
    let s := blend e c B.side (signs σ)
    let w := ∑ g, amounts B D g
    let fee := ∑ g, weights B D g
    let A := (chain v.base U₀ δ₀ l₀).trans A₀
    Authorized n r η N x t board₀ d addr solver c₁ δ ∧
      ∃ β x₀ Z₀ q t' P' A₁ B₀ E X K, Filled Γ c β univ ∧
      Replacement β c.hidden p s τ (signs σ) w fee Q A x₀ Z₀ q t' P' A₁ B₀ E X ∧
      Restored β c.hidden p s τ w fee H A Z₀ q K ∧
      (∀ i, i ∈ Z₀ ↔ i ∈ hit solver d (Branched.ticket τ₃) e) ∧
      (∀ i : Fin m, o.2.1 i.val = true ↔ i ∈ Z₀) ∧
      Flipped o.2.2 e B D d l₀ Z₀
        (contactForm B.sockets B U D l₀ (Pad e (forestForm H A₀))) K s := by
  have g₀ : d.2.1.2 = p₁ := by rw [past];rfl
  have b := recipe.book.mass
  have y₀ := recipe.book.scale.2
  have h := f.room.width
  have z := f.room.rank
  have l := f.broad
  have r₀ : 0 < η^12 := pow_pos f.positive _
  have s₀ : d.2.1.2 ≤ 4096*N := by
    rw [g₀]
    have := label_count τ₃;omega
  have sized := h₀.size (r':=64*η^12) (U':=4096*N)
    (by omega : R.m ≤ _) (by omega) s₀ (by omega) (by omega) step
  obtain ⟨fee,β,x₀,Z,q,t',P',A₁,B₀,E,X,K,fill,rp,rs,hm⟩ :=
    v.selected g a (sign_odd σ) t.nodup t.full x' y leg alg (recipe.catalogue past h₀) sized
  have q₀ := recipe.verified
  rw [recipe.color] at q₀ m₁
  have p := h₀.ticket_mask g₀ labels hm
  obtain ⟨b₁,b₂⟩ := v.rescue a g t q₀ recipe.rows recipe.anchors w m₁ old f h₀ rfl
    step rank u p rs
  exact ⟨⟨h₀.allowEntry u f.positive f.broad h s₀ rank fee,b₁⟩,β,x₀,Z,q,t',P',A₁,B₀,
    E,X,K,fill,rp,rs,hm,p,b₂⟩

end Ledger
end NR53.Wedge.Spin.Deferred
