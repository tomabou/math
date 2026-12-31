import NR53.WideLabHandUndo

/-! The original sample equalities identify both the primal columns and each internal old contact. -/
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

theorem sampled_first (h : Confined G L) (w : Spin.Samples L G W₀ C)
    (i : Fin n) (a : i ∈ L) : mat G (axis F i) = W₀ i := by
  change (vac (G 1))⁻¹ • firstVec (G (basisElt F i)) = _
  rw [h.one,map_one,inv_one,one_smul,w.axis_at _ a,first_atom]

theorem sampled_second (h : Confined G L) (w : Spin.Samples L G W₀ C)
    (i : Fin n) (a : i ∈ L) (j : Fin n) (b : j ∈ L) :
    (form G).val (axis F i) (axis F j) = C i j := by
  rw [form_apply,h.one,map_one,div_one]
  change vac (G (basisElt F i * basisElt F j)) = _
  rw [w.pair_at _ a _ b]
  simp

theorem origin_quiet (a : Original B P τ₀ π₀ γ U) (g : V) :
    Quiet (footprintAt B g) (player (original n) U g) :=
  .entrance (a.confined g) (fun _ t => here t)

theorem Original.initial_axis (a : Original B P τ₀ π₀ γ U) (t : CutList l₀)
    (g : V) (v : i ∈ B.area g) :
    (firstStep U l₀).transfer (axis F (original n i)) =
      incl F (original n) (mat (U g) (axis F i)) := by
  refine (Quiet.active (origin_quiet a) (apart B) t.nodup (t.all g) (here v)).1.trans ?_
  change Circuit.extend (original n) (mat (U g)) (axis F (original n i)) = _
  rw [← incl_axis,extend_on]

theorem Closing.old_charges (h₀ : Closing d e B D k σ H) (t : CutList l₀)
    (a : Original B P τ₀ π₀ γ U) (w : Witness B x C root d₀ γ U)
    (b : Flip.Encodes board₀ C (rowBits n r)) (i j : Fin (span n)) :
    d.due true board₀ i.val j.val = physical (firstStep U l₀).contact i j := by
  refine h₀.ledger_value (origin_quiet a) t ?_ i j
  intro g i m j z
  obtain ⟨v,_,y⟩ := (w g).2
  change Flip.cell board₀ i.val j.val =
    (form (U g)).val (Crop.take F (original n) (axis F (original n i)))
      (Crop.take F (original n) (axis F (original n j)))
  rw [take_axis,take_axis,b.read,sampled_second (a.confined g) y _ m _ z]

theorem Anchored.is_virtual (a : Anchored B x r D₀ H₀ d₀)
    (q : Verified x C root s) (t : r ≤ n) (i : Fin n) :
    inVirtual (tables n r D₀ H₀ x) i.val = true ↔ ∃ g, i ∈ B.area g := by
  rw [in_virtual q t]
  constructor
  · rintro ⟨j,d,c,m⟩
    obtain ⟨g,rfl⟩ := a.cover j d c
    exact ⟨g,by rw [a.region,← q.by_cut (a.cuts g).1];exact (q.by_cut c.1).mpr m⟩
  rintro ⟨g,m⟩
  exact ⟨_,_,a.cuts g,by rwa [← a.region]⟩

end Ledger
end NR53.Wedge.Spin.Deferred
