import NR15.Root.MdWave
import NR15.Tier.FaRecall

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Mid
open NR53 NR53.Branched NR53.Branched.UpperFile
open NR53.Front (Pile)
open NR53.Wedge Spin Spin.Deferred Spin.Deferred.Nested Wedge.Recover
open NR53.Phys NR53.Phys.Reader.Collect.Balance NR53.Branched.Rescan.Period
open NR15.Flag Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {δ : ℝ}
  {n h t m j d D i l k : ℕ} {T : ι → ℝ} {M : Mem (Pile F)}
  {s : Fin n → Bool} {r ρ φ : Fin n → Fin n}
  {c : Upper (Fin n)} {π τ χ : Fin n → ℤ}
  {Q : FamilyOut F (Fin n)} {Δ : Set (Fin n)} {W Z : List (Fin n)}
  {A K : Form F (Fin n → F)}
  {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {u y : Ext F (Fin n → F)} {w b : ℤ} {V : Grid F}
abbrev Shelf (F : Type) := (Tableau F × Replace.Packet F) × Mem ℕ × Mem Bool
namespace Shelf
variable (z : Shelf F)
abbrev width := z.1.1.1.1
abbrev board := z.1.1.1
abbrev fee := z.1.1.2
abbrev old := z.1.2
abbrev owner := z.2.1
abbrev cut := z.2.2
abbrev launch (v w : Mem Bool) : Wave F := (z.1,z.2,v,w)
def skin : Shelf F := ((z.1.1,(z.old.1,z.old.2.1,fun _ _ => 0)),z.2)
def after (v w : Mem Bool) : Shelf F :=
  let y := (launch z v w).answer
  (y.1,y.2.1,z.cut)
end Shelf

/-- A physical shelf is the information needed for a new query, without
committing to or computing a real representative below its frozen sites. -/
structure Shelf.Ok (z : Shelf F) (c : Upper (Fin n)) (r ρ : Fin n → Fin n)
    (π τ : Fin n → ℤ) (s : Fin n → Bool) (Q : FamilyOut F (Fin n))
    (A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F))
    (A : Form F (Fin n → F)) : Prop where
  width : z.width = n
  tape : Upper.Kept (orderTag n z.old).Known true 0 c ρ π τ (signs s) Q A₀
  length : z.old.1 = c.nodes
  uniform : c.uniform (signs s)
  direct : Legal τ (signs s) A
  openAt : Blank c.full A
  values : Flip.Encodes z.board (Spin.physical (forestForm A A₀)) s
  fees : ∀ i : Fin n, z.fee i.val = π i
  names : ∀ i : Fin n, z.owner i.val = (r i).val
  virtual : ∀ i : Fin n, z.cut i.val = true ↔ i ∈ c.hidden
  fixed : ∀ i, r (r i) = r i
  labels : Refill.Labels r ρ c
  leaves : c.FitsLeaves π (signs s)
  lasting : c.Lasting ρ (signs s)
  scope : ∀ i ∉ c.zone, r i = i

structure Shelf.Seen (z : Shelf F) (V : Grid F) (c : Upper (Fin n)) (r ρ : Fin n → Fin n)
    (π τ : Fin n → ℤ) (s : Fin n → Bool) (Q : FamilyOut F (Fin n))
    (A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F))
    (A : Form F (Fin n → F)) : Prop where
  upper : Upper.Routed (orderTag n z.old) (recall r z.old s V) true 0 c ρ π τ (signs s) Q A₀
  top : recall r z.old s V z.old.1 Set.univ A

variable {z : Shelf F} {v ω : Mem Bool}
theorem Shelf.Ok.wave {c : Upper (Fin z.width)} {r ρ : Fin z.width → Fin z.width}
    {π τ : Fin z.width → ℤ} {s : Fin z.width → Bool} {Q : FamilyOut F (Fin z.width)}
    {A₀ : Ext F (Fin z.width → F) ≃ₗ[F] Ext F (Fin z.width → F)}
    {A : Form F (Fin z.width → F)}
    {Δ : Set (Fin z.width)} {W : List (Fin z.width)}
    (e : Shelf.Ok z c r ρ π τ s Q A₀ A)
    (picks : ∀ i : Fin z.width, v i.val = true ↔ i ∈ Δ)
    (singles : ∀ i : Fin z.width, ω i.val = true ↔ i ∈ W)
    (unique : W.Nodup) (outside : ∀ i ∈ W, i ∉ c.zone) (contained : Δ ⊆ c.zone) :
    Wave.Ready (z.launch v ω) true c r ρ π τ s Q A₀ A Δ W :=
  ⟨e.tape,e.length,e.uniform,e.direct,e.openAt,e.values,e.fees,e.names,e.virtual,
    picks,singles,unique,outside,contained,e.fixed,e.labels,e.leaves,e.lasting⟩

theorem Shelf.Ok.retained (e : Shelf.Ok z c r ρ π τ s Q A₀ A)
    (picks : ∀ i : Fin n, v i.val = true ↔ i ∈ Δ)
    (singles : ∀ i : Fin n, ω i.val = true ↔ i ∈ W)
    (unique : W.Nodup) (outside : ∀ i ∈ W, i ∉ c.zone) (contained : Δ ⊆ c.zone)
    (h₀ : Q w b u y) (a : w+weight τ W = 0)
    (h : vac (A.C (term F W.reverse * u)) ≠ 0) (ch : Chose Δ c.zone A₀ u) :
    ∃ r' φ Z q Q' A₁ C H,
      Upper.Reversal c ρ φ π τ (signs s) A₀ A w b u Z W q Q' A₁ C H ∧
      Shelf.Ok (z.after v ω) c r' φ (twist (Z++W) π) q (switched s (Z++W)) Q' A₁ C ∧
      (∀ i, r (r' i) = r i) ∧ (∀ i ∉ c.hidden, r' i = r i) ∧
      Flip.Encodes (z.launch v ω).answer.2.2 (Spin.physical H) (switched s (Z++W)) := by
  have w₀ := e.width
  subst n
  obtain ⟨r',φ,Z,q,Q',A₁,C,H,g,k,f,o⟩ :=
    (e.wave picks singles unique outside contained).act h₀ a h ch
  refine ⟨r',φ,Z,q,Q',A₁,C,H,g.reversal,
    ⟨?_,k.tape,k.length,k.uniform,k.display.legal,k.display.cross,k.clear,?_,
      k.names,e.virtual,k.fixed,k.labels,k.leaves,k.lasting,?_⟩,f,o,k.correction⟩
  · exact k.clear.size
  · intro i
    exact congrFun k.fees _
  · intro i t
    exact (o _ (fun h => t (c.hidden_subset h))).trans (e.scope i t)

end NR15.Root.Mid
