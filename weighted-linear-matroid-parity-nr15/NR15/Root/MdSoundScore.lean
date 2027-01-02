import NR15.Root.MdSoundClamp
import NR15.Root.MdSoundRead
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Nested
open Matrix Finset Module Skew
open Wedge.Recover Ledger
variable {V F : Type} [Field F] [DecidableEq F] [Fintype V] [DecidableEq V] {m : ℕ}
variable {r₀ : Bool} {g : V}
  {B : Base V m} {D : V → Act F m} {θ ρ : (Fin m) → (Fin m)} {π₀ π χ τ π₁ χ₂ p₂ s₂ : (Fin m) → ℤ}
  {l : ℤ} {j₀ i₀ : (Fin m)} {H : Form F ((Fin m) → F)}
  {Γ : V → Upper (Fin m)} {U : V → (Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F))} {P : V → Tagged F (Fin m) (Fin m)}
  {l₀ l₁ : List V} {S₀ S₁ : Finset V}
  {c d a₁ a₂ : Upper (Fin m)} {β : Spin.Structure (Fin m)}
  {Q Q' : FamilyOut F (Fin m)}
  {A₀ A₁ G₀ G₁ : Ext F ((Fin m) → F) ≃ₗ[F] Ext F ((Fin m) → F)}

variable {z : Storage B D θ π₀ Γ U P}

open Replace.Adaptive
open scoped Classical
variable {r₃ : Session F (Fin m)} {r₄ : ℕ → ℤ} {Δ : Set (Fin m)} {idx : ℕ}
variable {κ : Archive F (Fin m)} {top : ℕ → ℕ} {bottom : V → ℕ} {time : V → ℤ}
  {o₀ : ℕ} {v₁ : Fin m → F}
  {w₁ w₂ : ℤ}

local notation "Op" => Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)
open NR15.Tier.Track
variable {gate : Set (Fin m) → Prop} {Ξ : Set (Fin m)}
def Scored (gate : Set (Fin m) → Prop) (Ξ : Set (Fin m)) (_z : Storage B D θ π₀ Γ U P)
    (r₃ : Session F (Fin m)) (r₄ : ℕ → ℤ) (Δ : Set (Fin m)) (idx : ℕ)
    (c : Upper (Fin m)) (β : Upper (Fin m)) (S : Finset V)
    (π₁ χ₂ τ χ : Fin m → ℤ) (Q : FamilyOut F (Fin m)) (A₀ : Op) :=
  ∃ l : List V, l.Nodup ∧ l.toFinset = S ∧
    Projected gate Ξ r₃ r₄ Δ idx Eq P (↑S : Set V)
      β θ c.hidden π₁ χ₂ τ χ (∑ g ∈ S, Ledger.amounts B D g) (∑ g ∈ S, Ledger.weights B D g)
      Q A₀ ((Ledger.chain B U D l).trans A₀)

theorem Scored.rise {v : Fin m → F} {t : v j₀ = 1}
    (u : Scored gate Ξ z r₃ r₄ Δ idx c d S₀ π₁ χ₂ τ χ Q A₀)
    (o : ∀ i, χ₂ i % 2 = 1) (y : ∀ i, χ i % 2 = 1)
    (f : Fills Γ c d S₀) (m' : Ledger.Complete (.refl _) B c)
    (b : 0 < l) (pin : j₀ ∈ c.zone) (g : Legal τ χ H) (w : Allowed τ χ j₀ v)
    (co : Confined A₀ c.zone) (sp : Spin A₀)
    (off : Confined (liftAt H j₀ v t) c.zone)
    (a : Realizes (stretch τ j₀ l) χ (installed Q τ H j₀ v) (stars F j₀ c.zone))
    {K : Form F (Fin m → F)}
    (r : Sources z κ p₂ s₂ K top r₃ r₄ Δ)
    (d₀ : Probe κ p₂ s₂ (Spin.physical K) o₀ c.zone π τ χ l j₀ v (A₀.trans (liftAt H j₀ v t)))
    (e₀ : top o₀ = idx + d.nodes)
    (cut : gate c.zone → Below Γ c.zone)
    (more : gate c.zone → Echo Ξ c.zone π₁ (stretch τ j₀ l) 0 (A₀.trans (liftAt H j₀ v t))) :
    Scored gate Ξ z r₃ r₄ Δ idx (.rise l c) (.rise l d) S₀ π₁ χ₂ (stretch τ j₀ l) χ
      (installed Q τ H j₀ v) (A₀.trans (liftAt H j₀ v t)) := by
  obtain ⟨k,n,q,v⟩ := u
  have test := r d₀ (sp.chain (lift_spin _ _ _ _)) (co.thenOp off) pin n (q.symm ▸ f.closed z m')
  rw [e₀,f.zone] at test
  rw [f.zone] at pin off a cut more
  have can (g : gate d.zone) : ∀ i ∈ c.hidden, False := by
    intro i u
    obtain ⟨j,w,t⟩ := f.complete u
    apply cut g j
    rw [← f.zone]
    exact (f.subset w).trans c.hidden_subset
  refine ⟨k,n,q,v.high o y b pin g w off a test can ?_⟩
  intro gg
  have e : k = [] := by
    by_contra h
    obtain ⟨j,t⟩ := List.exists_mem_of_ne_nil _ h
    have b : B.axis j ∈ (Γ j).zone := by rw [z.zone];exact B.mem j
    exact can gg _ (f.subset (q ▸ List.mem_toFinset.mpr t) b)
  rw [e,Ledger.chain]
  rw [f.zone] at co
  exact ⟨(co.thenOp off).one,more gg⟩

theorem Scored.adjust
    (u : Scored gate Ξ z r₃ r₄ Δ idx c d S₀ π₁ χ₂ τ χ Q A₀)
    (o : ∀ i, χ₂ i % 2 = 1) (y : ∀ i, χ i % 2 = 1)
    (f : Fills Γ c d S₀) (w : ∀ i ∈ c.zone, τ i = p₂ i ∧ χ i = s₂ i) :
    Scored gate Ξ z r₃ r₄ Δ idx c d S₀ π₁ χ₂ p₂ s₂ Q A₀ := by
  obtain ⟨l,n,m,r⟩ := u
  rw [f.zone] at w
  exact ⟨l,n,m,r.adjust o y (fun i t => ⟨rfl,rfl,w i t⟩)⟩

/-! A disjoint union concatenates the two lower chains in postorder. -/
set_option maxHeartbeats 780000 in
theorem Scored.join (g : Fills Γ c d S₀) (h : Fills Γ a₁ a₂ S₁)
    (u : Scored gate Ξ z r₃ r₄ Δ idx c d S₀ π₁ χ₂ τ χ Q A₀)
    (v : Scored gate Ξ z r₃ r₄ Δ (idx+d.nodes) a₁ a₂ S₁ π₁ χ₂ τ χ Q' A₁)
    (sep : Disjoint c.zone a₁.zone) (f : Confined A₀ c.zone)
    (o : ∀ i, χ₂ i % 2 = 1) (y : ∀ i, χ i % 2 = 1) :
    Scored gate Ξ z r₃ r₄ Δ idx (.merge c a₁) (.merge d a₂) (S₀ ∪ S₁) π₁ χ₂ τ χ (combine Q Q') (A₀.trans A₁) := by
  obtain ⟨l,n,t,r⟩ := u
  obtain ⟨k,m,w,s⟩ := v
  have dd := g.disjoint h z sep
  refine ⟨l++k,?_,by rw [List.toFinset_append,t,w],?_⟩
  · apply List.nodup_append.mpr
    refine ⟨n,m,?_⟩
    intro i p j q e
    subst j
    exact Finset.disjoint_left.mp dd (t ▸ List.mem_toFinset.mpr p) (w ▸ List.mem_toFinset.mpr q)
  rw [sum_union dd,sum_union dd,coe_union,z.factor h w sep f]
  have u : Disjoint d.zone a₂.zone := by rw [← g.zone,← h.zone];exact sep
  exact r.join s (Set.disjoint_left.mpr fun _ a b => Finset.disjoint_left.mp dd a b) u o y

/-! A virtual boundary uses its old address and its current length. -/
set_option maxHeartbeats 1100000 in
theorem Scored.cut (r : Resonated z bottom time r₃ r₄ Δ)
    (same : ∀ L ⊆ (Γ g).zone, gate L → Below Γ L ∧ (∀ i ∈ L, i ∈ Δ ↔ i ∈ Ξ))
    (v₀ : β.zone = (Γ g).zone) (b₀ : bottom g = idx) (d : time g = l)
    (h : Hinged (.refl _) B D (.cut l β) ρ π χ π₀ π₁ χ₂)
    (y : 0 < l) (u : j₀ ∈ β.zone) (a : ∀ i ∈ β.zone, ρ i = j₀)
    (b : ∀ i ∈ β.zone, π i = τ i) :
    Scored gate Ξ z r₃ r₄ Δ idx (.cut l β) (.rise l (Γ g)) {g} π₁ χ₂ τ χ (leaf F τ χ j₀ β.zone) (LinearEquiv.refl F _) := by
  obtain ⟨g',v⟩ := h.covered l β ⟨rfl,rfl⟩
  have eq : β.zone = (Γ g').zone := by
    rw [z.zone]
    exact Set.ext (fun i => (v.zone i).symm)
  have gg : g' = g := by
    have n : j₀ ∈ (Γ g).zone := v₀ ▸ u
    rw [z.zone] at n
    exact B.eq ((v.zone j₀).mpr u) n
  subst g'
  have j : j₀ = (D g).pin := (a j₀ u).symm.trans (v.pin j₀ u)
  let p := stretch (edge (B.axis g) (D g).pin (B.price g)) (D g).pin l
  let s := edge (B.axis g) (D g).pin B.side
  have price (i) (m : i ∈ β.zone) : p i = τ i := (v.fee i m).symm.trans (b i m)
  have color (i) (m : i ∈ β.zone) : s i = χ i := (v.hue i m).symm
  refine ⟨[g],by simp,by simp,?_⟩
  rw [sum_singleton,sum_singleton,coe_singleton,Upper.hidden,← Crop.leaf_change u price color,j,eq]
  have step := r g (d.symm ▸ y)
  dsimp only at step
  rw [d,b₀] at step
  apply (step.clamp (gate:=gate) (Ξ:=Ξ) (.inr same)).adjust z.odd (edge_odd z.odd _ _)
  intro i v
  have m : i ∈ β.zone := eq.symm ▸ (show i ∈ (Γ g).zone from v)
  exact ⟨(h.enclave i m).1.symm,(h.enclave i m).2.symm,price i m,color i m⟩

end NR53.Wedge.Spin.Deferred.Nested
