import NR15.Root.MdPorts
import NR15.Root.MdUnlock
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

/-- The two mandatory entries per frozen child are flipped together with
the chosen real and older virtual endpoints. -/
def cash (d : Desk F) (b : Flip.Board F) (mask : Mem Bool) : Ledger.Output F :=
  (b,withdrawn d mask,Ledger.checkout d b mask)

local notation "emb" => (Function.Embedding.refl (Fin n))
variable {board : Flip.Board F} {mask : Mem Bool} {desk : Desk F}

theorem Saved.collect (z : Saved B θ π₀ Γ U O) (path : Lineage B D)
    (t : CutList l₀) (b : Upper.Build true c ρ π τ χ Q A₀)
    (g : Synced emb B D c ρ π χ)
    (h₀ : Closing desk emb B D u σ (forestForm M A₀)) (color : signs σ = χ)
    (v : ∀ i : Fin n, mask i.val = true ↔ i ∈ Z₀)
    (y : Flip.Encodes board
      (Spin.physical (contactForm B.sockets B U D l₀ (Pad emb (forestForm M A₀))))
      (inputColor desk.screen B D))
    (j : Restored d θ φ c.hidden (blend emb c π₀ π) (blend emb c B.side χ) τ
      (∑ g, Ledger.amounts B D g) (∑ g, Ledger.weights B D g)
      M ((Ledger.chain B U D l₀).trans A₀) Z₀ p₂ K) :
    Flipped (cash desk board mask) emb B D desk l₀ Z₀
      (contactForm B.sockets B U D l₀ (Pad emb (forestForm M A₀))) K
      (blend emb c B.side χ) := by
  have e := (z.storage path).compiled z.operator B.sockets t.nodup h₀.valid (forestForm M A₀)
  obtain ⟨l,p₀,p₁⟩ := Circuit.principal_nested e b.operator b.confined.one j
  have r₂ := h₀.correct t v y l p₀
  exact ⟨r₂,h₀.checkout r₂ p₁,h₀.final_signs g color _ _⟩

/-- Witness for the linear and quadratic terms of the dormant subtrees. -/
structure Frozen (B : Base V n) (U : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F))
    (C : Matrix (Fin n) (Fin n) F)
    (T : (Fin n → F) →ₗ[F] (Fin n → F)) : Prop where
  ordinary : ∀ i, (∀ g, i ∉ B.area g) → T (axis F i) = axis F i
  action : ∀ g i, i ∈ B.area g → T (axis F i) = mat (U g) (axis F i)
  contact : ∀ g i, i ∈ B.area g → ∀ j, j ∈ B.area g →
    C i j = (form (U g)).val (axis F i) (axis F j)
  grade : ∀ i j, T (axis F i) j ≠ 0 → B.side j = B.side i

variable {C : Matrix (Fin n) (Fin n) F}
  {T : (Fin n → F) →ₗ[F] (Fin n → F)}
  {s : Fin n → Bool}
variable (z : Saved B θ π₀ Γ U O)
include z

theorem Saved.quiet (g : V) :
    Quiet (footprintAt B g) (player (original n) U g) :=
  .entrance (z.off g) (fun _ t => here t)

theorem Saved.effective (t : CutList l₀) (u : Frozen B U C T) :
    (firstStep U l₀).transfer = Circuit.extend (original n) T := by
  apply (Pi.basisFun F (Fin (Ledger.span n))).ext
  intro j
  rw [Pi.basisFun_apply]
  change (firstStep U l₀).transfer (axis F j) = Circuit.extend (original n) T (axis F j)
  by_cases e : j ∈ Set.range (original n)
  · obtain ⟨i,rfl⟩ := e
    rw [← incl_axis,extend_on]
    by_cases a : ∃ g, i ∈ B.area g
    · obtain ⟨g,f⟩ := a
      rw [incl_axis,u.action g _ f]
      refine (Quiet.active z.quiet (apart B) t.nodup (t.all g) (here f)).1.trans ?_
      change Circuit.extend (original n) (mat (U g)) (axis F (original n i)) = _
      rw [← incl_axis,extend_on]
    rw [u.ordinary i (not_exists.mp a),incl_axis]
    exact (Quiet.idle_axis z.quiet (l:=l₀)
      (fun g _ ⟨j,w,h⟩ => a ⟨g,(original n).injective h ▸ w⟩)).1
  rw [extend_out e]
  exact (Quiet.idle_axis z.quiet (l:=l₀) (fun _ _ ⟨i,_,h⟩ => e ⟨i,h⟩)).1

variable (h₀ : Closing desk (Function.Embedding.refl _) B D k σ H) (fr : Frozen B U C T)
include h₀ fr

theorem Saved.charges (t : CutList l₀) (y : Flip.Encodes board C s) (i j : Fin (Ledger.span n)) :
    desk.due true board i.val j.val = Spin.physical (firstStep U l₀).contact i j := by
  refine h₀.ledger_value z.quiet t ?_ i j
  intro g i m j v
  change Flip.cell board i.val j.val =
    (form (U g)).val (Crop.take F (original n) (axis F (original n i)))
      (Crop.take F (original n) (axis F (original n j)))
  rw [take_axis,take_axis,y.read,fr.contact g i m j v]

omit z fr in
theorem same_input (b : B.side = signs s)
    (g : V) (i : Fin n) (w : i ∈ B.area g) :
    inputColor desk.screen B D (original n i) = s i := by
  have y := h₀.input_color _ _ w
  rw [b] at y
  unfold Branched.signs at y
  cases p : inputColor desk.screen B D (original n i) <;>
    cases q : s i <;> simp [p,q] at y ⊢

theorem Saved.preserves (b : B.side = signs s)
    (v : Graded C s Bool.not) (t : CutList l₀) :
    Preserves (firstStep U l₀) (inputColor desk.screen B D) := by
  refine .series z.quiet (apart B) t.nodup (fun g => ?_)
  refine .direct (f:=mat (U g)) ?_ ?_
  · intro i j a
    by_cases p : i = j
    · rw [p]
    have m : i ∈ B.area g := by
      by_contra l
      rw [old_axis (z.off g) l] at a
      simp [axis,Ne.symm p] at a
    have l : j ∈ B.area g := by
      by_contra f
      rw [previous_row (z.off g) j f] at a
      simp [axis,Ne.symm p] at a
    have c := fr.grade i j (by rw [fr.action g _ m];exact a)
    rw [h₀.input_color g _ m,h₀.input_color g _ l] at c
    unfold Branched.signs at c
    cases y : inputColor desk.screen B D (original n i) <;>
      cases x : inputColor desk.screen B D (original n j) <;> simp [y,x] at c ⊢
  intro i j t
  change (form (U g)).val (axis F i) (axis F j) ≠ 0 at t
  have m : i ∈ B.area g := by
    by_contra p
    exact t (by rw [(z.off g).remote.no_contact p,LinearMap.zero_apply])
  have l : j ∈ B.area g := by
    by_contra p
    exact t (by rw [(form (U g)).skew,(z.off g).remote.no_contact p,
      LinearMap.zero_apply,neg_zero])
  rw [← fr.contact g _ m _ l] at t
  simpa only [Function.comp_apply,same_input h₀ b g _ m,same_input h₀ b g _ l] using v i j t

end NR53.Wedge.Spin.Deferred.Nested
