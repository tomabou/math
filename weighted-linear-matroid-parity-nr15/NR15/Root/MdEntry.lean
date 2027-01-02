import NR15.Root.MdFace
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Nested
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


open Elim Crop Circuit


open Ledger.Hand Replace Replace.Passage
local notation "emb" => (Function.Embedding.refl (Fin n))
variable {board : Flip.Board F} {mask : Mem Bool} {desk : Desk F}
variable {C : Matrix (Fin n) (Fin n) F} {T : (Fin n → F) →ₗ[F] (Fin n → F)}
  {s : Fin n → Bool} {α : Factors F} {map₀ : Hand.Mix F}
  {X₀ : (Fin n → F) ≃ₗ[F] (Fin n → F)}

def dress (n : ℕ) (α : Factors F) (mp : Hand.Mix F) (d : Desk F) (old : Flip.Board F) :=
  decorate true ((d,old),Hand.output (Hand.prepare n α mp (frontBoard d)))

theorem Saved.dressed (z : Saved B θ π₀ Γ U O) (h₀ : Closing desk emb B D k σ H)
    (t : CutList l₀) (fr : Frozen B U C T) (b : B.side = signs s)
    (y : Flip.Encodes board C s)
    (pr : Press n α X₀) (rev : reversed n map₀ X₀ T) :
    Flip.Encodes (dress n α map₀ desk board)
      (Spin.physical (contactForm B.sockets B U D l₀ (Pad emb H))) (inputColor desk.screen B D) := by
  have u := h₀.front t
  have c := z.effective t fr
  have k₀ := z.preserves h₀ fr b y.graded t
  let N := firstStep U l₀
  let G := transferOnly N.transfer
  let J := beforeEntry B D l₀ emb H
  have o : G.contact.val = 0 := rfl
  have z₁ : Preserves G (inputColor desk.screen B D) :=
    ⟨fun _ _ l => (l rfl).elim,k₀.rows⟩
  have out : Flip.Encodes (Hand.output (Hand.prepare n α map₀ (frontBoard desk)))
      (Spin.physical (G.add J)) (inputColor desk.screen B D) := by
    refine Hand.result pr u rev (Form.table_alt _ _) (z₁.add u.graded) ?_
    intro i j
    rw [Circuit.Part.relabel o,show G.transfer = Circuit.extend (original n) T from c]
  rw [← before_eq]
  refine decorated out (k₀.add u.graded) ?_
  intro i j
  rw [Circuit.Part.entry,z.charges h₀ fr t y,Circuit.Part.relabel o]
  rfl

end NR53.Wedge.Spin.Deferred.Nested

namespace NR53.Wedge.Spin.Deferred.Ledger.Masks.Palette
open Finset Matrix Skew Postorder.Split Contacts.Remap.Runs
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n m k b t j o q i : ℕ} {p r : Mem Bool} {X Y : Type} {ι : Type*} {T U : ι → ℝ} {w : Ids}
  {f : Mem ℕ} {g : Mem Bool} {d : Table}
local notation "pt" => Postorder.Split.cut
variable {z : Sheet}
variable {a₀ : Raw}
open Agenda Pack
open Replace.Adaptive
variable {s : Script} {x y : Grid F}
variable {a : Raw} {F₀ : Mem (ℤ × ℤ)} {prices : Mem ℤ}
  {τ : Mem ℤ} {χ : Fin m → ℤ} {g₀ : Mem ℤ}
  {μ : Pack.Strip} {u : Mem ℕ} {δ : ℝ}
variable {Δ : Set (Fin m)} {e : Fin m ↪ Fin n} {idx : Mem ℕ} {κ ω : Replace.Packet F}
  {ξ : Fin n → ℤ} {Z : List (Fin m)} {A : Set (Fin n)} {x₀ : Upper (Fin m)}
  {V : Type} [Fintype V] [DecidableEq V] {j₁ : V → Fin m} {B : Base V n}
variable {κ₁ : Archive F (Fin m)} {κ₀ : Archive F (Fin n)}
  {α : Spin.Structure (Fin m)} {z₂ : ℤ} {ρ : Fin m → Fin m}
  {D : V → Act F n} {π₁ : Fin m → ℤ}
open Columns
variable {γ : V → Spin.Structure (Fin n)} {base : V → ℕ}
  {x₁ : Agenda.Files} {W : V → ℤ}
variable {g₁ g₂ : V} {h₁ : ℕ}
open NR53.Nested
variable {z₀ : Grid Bool} {h : Mem Bool} {z₁ : Grove}
variable {u₀ u₁ : Assay F} {Λ : Set (Fin m)} {Z₁ : List (Fin n)}
  {A₁ : Form F (Fin n → F)} {f₁ : Module.Dual F (Fin n → F)}
variable {v₀ v₁ : Extension F}
variable {c₀ c₁ : Call F} {ε : Fin m ↪ Fin t}
open Circuit
variable {l₀ l₁ : List V} {Z₀ : List (Fin m)}
  {H H₀ : Form F (Fin m → F)} {G : Form F (Fin (Ledger.span n) → F)}
  {U₁ : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {f₀ : Module.Dual F (Fin m → F)}
variable {w₁ d₁ t₁ : ℤ}
open Branched
variable {d₀ : Desk F} {a₁ : Agenda.Plan} {σ : Fin m → Bool}
  {p₁ : ℕ} {τ₀ : Fin n → Fin p₁ → Prop} {P : V → Recover.Tagged F (Fin n) (Fin p₁)}
  {Γ : V → Spin.Structure (Fin m)} {δ₀ : V → Act F m}
  {U₀ : V → Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)}


open Phys Reader

open Phys.Reader.Collect.Balance
variable {M₁ N₁ : Mem (Front.Pile F)} {b₂ : Folio F} {b₀ : Flip.Board F}
  {o₂ : Ledger.Output F} {rol : ℕ → Grid F → Grid F}


variable {r₀ : Links} {y₀ : Flip.Request F} {χ₂ : Fin (Ledger.span n) → Bool}
theorem raw_port (l : Ledger.Carries r₀ e)
    (c : Flip.Encodes y₀.1 (Spin.physical G) χ₂)
    (v : ∀ i : Fin (Ledger.span n), y₀.2 i.val = true ↔ i ∈ wholeList e B l₁ Z) :
    Port (contactCall r₀ y₀ x) e B l₁ Z G := by
  have w : r₀.1 = n := l.size
  have p : y₀.1.1 = Ledger.span n := c.size
  refine ⟨⟨p,l.label,?_⟩,⟨r₀.2.2,?_,l.pos⟩,v,?_⟩
  · intro i
    change recoverIndex r₀.1 r₀.2.2 (original n (e i)).val = _
    rw [w,recover_original,l.pos]
  · change recoverIndex r₀.1 r₀.2.2 = _
    rw [w]
  intro i h j
  have a : i.val < y₀.1.1 := p.symm ▸ i.isLt
  have b : j.val < y₀.1.1 := p.symm ▸ j.isLt
  refine ((direct y₀).read a h b).trans ?_
  change Flip.cell y₀.1 (identities _ _) (identities _ _) = _
  rw [identities_at a,identities_at b,c.read]

section
variable {C : Matrix (Fin n) (Fin n) F} {M : Form F (Fin m → F)} {s₂ : Fin m → ℤ} {χ₃ : Fin n → Bool}

set_option maxHeartbeats 750000 in
theorem Folio.raw_certificate
    (v : InputRules b₂.notice b₂.orders r p e B j₁ γ base b₂.upper b₂.tape Δ
      x₀ D ρ π₁ H k σ ξ) (w : b₂.width = n)
    (c : Checked m b₂.upper) (d : Checked n b₂.tape)
    (y : Uses m b₂.upper M₁)
    (u : Uses n b₂.tape N₁)
    (f : Flip.Encodes o₂.1 (Spin.physical (contactForm B.sockets B U₁ D l₁ (Pad e H))) χ₂)
    (names : ∀ i : Fin (Ledger.span n), o₂.2.1 i.val = true ↔ i ∈ wholeList e B l₁ Z₀)
    (p₀ : Flip.Encodes b₀ C χ₃)
    (r₁ : Spin.physical H₀ = C.submatrix e e)
    (r₂ : Rolled rol e B U₁ D l₁) (l : CutList l₁)
    (a : ∀ i, i ∈ Z₀ ↔ i ∈ Δ) :
    ∃ x y, Detailed b₂.notice b₂.orders r p e B j₁ γ base
      b₂.upper b₂.tape Δ x₀ D ρ π₁ H k σ ξ U₁ l₁ Z₀ H₀
      (b₂.main M₁ N₁ o₂ rol) (b₂.ordinary M₁ N₁ b₀) x y := by
  have q := Folio.summaries (b₂:=b₂) v.maps w c d y u
  have k₁ := v.close.stored.link
  refine ⟨_,_,v,inquiries q r₂ (c₀:=(b₂.main M₁ N₁ o₂ rol)) (c₁:=(b₂.ordinary M₁ N₁ b₀)) rfl rfl,
    raw_port k₁ (y₀:=(Folio.mainRequest o₂)) f names,?_,c,d,l,a⟩
  have sz : b₂.dim = m := v.maps.width.symm
  unfold Folio.ordinary
  rw [sz]
  exact ordinary_port k₁ (y₀:=(b₂.oldRequest b₀)) p₀ r₁ v.asked

end


end NR53.Wedge.Spin.Deferred.Ledger.Masks.Palette
