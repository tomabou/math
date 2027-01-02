import NR15.Tier.ZcEcho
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
def Below (Γ : V → Upper (Fin m)) (L : Set (Fin m)) := ∀ g, ¬ (Γ g).zone ⊆ L

def Resonated (_z : Storage B D θ π₀ Γ U P)
    (bottom : V → ℕ) (time : V → ℤ)
    (r₃ : Session F (Fin m)) (r₄ : ℕ → ℤ) (Δ : Set (Fin m)) :=
  ∀ g, 0 < time g →
    let a := B.axis g
    let b := (D g).pin
    let p := B.price g
    let s := B.side
    let v := stretch (edge a b p) b (time g)
    let u := edge a b s
    Reserved (Below Γ) r₃ r₄ Δ (bottom g) Eq P {g}
      (.rise (time g) (Γ g)) θ (Γ g).zone (π₀) s v u (gap a b p) (gap a b s)
      (leaf F v u b (Γ g).zone) (LinearEquiv.refl F _) ((U g).trans ((D g).op a))

def Recorded (_z : Storage B D θ π₀ Γ U P)
    (r₃ : Session F (Fin m)) (r₄ : ℕ → ℤ) (Δ : Set (Fin m)) (idx : ℕ)
    (c : Upper (Fin m)) (β : Upper (Fin m)) (S : Finset V)
    (π₁ χ₂ τ χ : Fin m → ℤ) (Q : FamilyOut F (Fin m)) (A₀ : Op) :=
  ∃ l : List V, l.Nodup ∧ l.toFinset = S ∧
    Reserved (Below Γ) r₃ r₄ Δ idx Eq P (↑S : Set V)
      β θ c.hidden π₁ χ₂ τ χ (∑ g ∈ S, Ledger.amounts B D g) (∑ g ∈ S, Ledger.weights B D g)
      Q A₀ ((Ledger.chain B U D l).trans A₀)

theorem Recorded.rise {v : Fin m → F} {t : v j₀ = 1}
    (u : Recorded z r₃ r₄ Δ idx c d S₀ π₁ χ₂ τ χ Q A₀)
    (o : ∀ i, χ₂ i % 2 = 1) (y : ∀ i, χ i % 2 = 1)
    (f : Fills Γ c d S₀) (m' : Ledger.Complete (.refl _) B c)
    (b : 0 < l) (pin : j₀ ∈ c.zone) (g : Legal τ χ H) (w : Allowed τ χ j₀ v)
    (co : Confined A₀ c.zone) (sp : Spin A₀)
    (off : Confined (liftAt H j₀ v t) c.zone)
    (a : Realizes (stretch τ j₀ l) χ (installed Q τ H j₀ v) (stars F j₀ c.zone))
    {K : Form F (Fin m → F)}
    (r : Sources z κ p₂ s₂ K top r₃ r₄ Δ)
    (d₀ : Probe κ p₂ s₂ (Spin.physical K) o₀ c.zone π τ χ l j₀ v (A₀.trans (liftAt H j₀ v t)))
    (e₀ : top o₀ = idx + d.nodes) :
    Recorded z r₃ r₄ Δ idx (.rise l c) (.rise l d) S₀ π₁ χ₂ (stretch τ j₀ l) χ
      (installed Q τ H j₀ v) (A₀.trans (liftAt H j₀ v t)) := by
  obtain ⟨k,n,q,v⟩ := u
  have test := r d₀ (sp.chain (lift_spin _ _ _ _)) (co.thenOp off) pin n (q.symm ▸ f.closed z m')
  rw [e₀,f.zone] at test
  rw [f.zone] at pin off a
  refine ⟨k,n,q,v.high o y b pin g w off a test ?_⟩
  intro g i u
  obtain ⟨j,w,t⟩ := f.complete u
  apply g j
  rw [← f.zone]
  exact (f.subset w).trans c.hidden_subset

theorem Recorded.adjust
    (u : Recorded z r₃ r₄ Δ idx c d S₀ π₁ χ₂ τ χ Q A₀)
    (o : ∀ i, χ₂ i % 2 = 1) (y : ∀ i, χ i % 2 = 1)
    (f : Fills Γ c d S₀) (w : ∀ i ∈ c.zone, τ i = p₂ i ∧ χ i = s₂ i) :
    Recorded z r₃ r₄ Δ idx c d S₀ π₁ χ₂ p₂ s₂ Q A₀ := by
  obtain ⟨l,n,m,r⟩ := u
  rw [f.zone] at w
  exact ⟨l,n,m,r.adjust o y (fun i t => ⟨rfl,rfl,w i t⟩)⟩

/-! A disjoint union concatenates the two lower chains in postorder. -/
set_option maxHeartbeats 780000 in
theorem Recorded.join (g : Fills Γ c d S₀) (h : Fills Γ a₁ a₂ S₁)
    (u : Recorded z r₃ r₄ Δ idx c d S₀ π₁ χ₂ τ χ Q A₀)
    (v : Recorded z r₃ r₄ Δ (idx+d.nodes) a₁ a₂ S₁ π₁ χ₂ τ χ Q' A₁)
    (sep : Disjoint c.zone a₁.zone) (f : Confined A₀ c.zone)
    (o : ∀ i, χ₂ i % 2 = 1) (y : ∀ i, χ i % 2 = 1) :
    Recorded z r₃ r₄ Δ idx (.merge c a₁) (.merge d a₂) (S₀ ∪ S₁) π₁ χ₂ τ χ (combine Q Q') (A₀.trans A₁) := by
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
theorem Recorded.cut (r : Resonated z bottom time r₃ r₄ Δ)
    (v₀ : β.zone = (Γ g).zone) (b₀ : bottom g = idx) (d : time g = l)
    (h : Hinged (.refl _) B D (.cut l β) ρ π χ π₀ π₁ χ₂)
    (y : 0 < l) (u : j₀ ∈ β.zone) (a : ∀ i ∈ β.zone, ρ i = j₀)
    (b : ∀ i ∈ β.zone, π i = τ i) :
    Recorded z r₃ r₄ Δ idx (.cut l β) (.rise l (Γ g)) {g} π₁ χ₂ τ χ (leaf F τ χ j₀ β.zone) (LinearEquiv.refl F _) := by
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
  apply step.adjust z.odd (edge_odd z.odd _ _)
  intro i v
  have m : i ∈ β.zone := eq.symm ▸ (show i ∈ (Γ g).zone from v)
  exact ⟨(h.enclave i m).1.symm,(h.enclave i m).2.symm,price i m,color i m⟩

/-! Join real subtrees, delayed roots and their ancestors in one price session. -/
set_option maxHeartbeats 1450000 in
theorem record_offers
    (r : Sources z κ p₂ s₂ H top r₃ r₄ Δ)
    (s : Resonated z bottom time r₃ r₄ Δ)
    (b : Upper.Kept (Probe κ p₂ s₂ (Spin.physical H)) r₀ o₀ c ρ π τ χ Q A₀)
    (h : Hinged (.refl _) B D c ρ π χ π₀ π₁ χ₂)
    (y : Ledger.Complete (.refl _) B c)
    (f : Schedule Γ top bottom time o₀ idx c d S₀) :
    Recorded z r₃ r₄ Δ idx c d S₀ π₁ χ₂ τ χ Q A₀ := by
  induction b generalizing idx d S₀ with
  | real b =>
    cases f with
    | real t =>
      refine ⟨[],by simp,rfl,?_⟩
      rw [sum_empty,sum_empty,coe_empty]
      exact (real_booked (r.real b h.sign ((Fills.real _).closed z y) t)).without.adjust h.sign h.sign
        (fun i t => by
          obtain ⟨u,w⟩ := h.ordinary i t (by simp [Upper.hidden])
          exact ⟨u.symm,w.symm,rfl,rfl⟩)
  | cut a b q t _ =>
    cases f with
    | cut m e d => exact Recorded.cut s m e d h a b q t
  | @merge o c d ρ π p s P₀ Q₀ A₀ R l k sep x w =>
    cases f with
    | merge f g _ =>
      have a : Ledger.Complete (.refl _) B c := by
        intro i u j t
        exact Or.resolve_right (y i (.inl u) j t)
          (fun a => Set.disjoint_left.mp sep u (d.hidden_subset a))
      have v : Ledger.Complete (.refl _) B d := by
        intro i u j t
        exact Or.resolve_left (y i (.inr u) j t)
          (fun a => Set.disjoint_left.mp sep (c.hidden_subset a) u)
      exact Recorded.join f.filled g.filled (x (h.first sep) a f)
        (w (h.second sep) v g) sep l.clean.build.confined h.odd h.sign
  | @raise o c ρ π p s Q A₀ l j v pin H₀ u a m g t off _ small _ z₀ d ih =>
    cases f with
    | rise f k =>
      exact (ih h.child y f).rise h.odd h.sign f.filled y a m t g
        u.clean.build.confined u.clean.build.operator
        (isolated (h:=pin) m off small) (z₀ l a) r d k
  | adjust _ o eq ih =>
    exact (ih (h.before o (fun i m => ⟨(eq i m).1,(eq i m).2.2⟩)) y f).adjust
      h.odd o f.filled (fun i m => ⟨(eq i m).2.1,(eq i m).2.2.1⟩)

/-! The delayed chain can be evaluated in the fixed order used at the entry of the period. -/
theorem Storage.finishEcho (z : Storage B D θ π₀ Γ U P)
    (h : Synced (.refl _) B D c ρ π χ)
    (b : Upper.Kept κ.Known r₀ 0 c ρ π τ χ Q A₀)
    (g : FitsInside c.full A₀ (Spin.physical H))
    (o : ∀ i, χ i % 2 = 1) (a : l₀.Nodup) (t : l₀.toFinset = univ)
    (r : Sources z κ π χ H top r₃ r₄ Δ)
    (s : Resonated z bottom time r₃ r₄ Δ)
    (f : Schedule Γ top bottom time 0 0 c d S₀) :
      Reserved (Below Γ) r₃ r₄ Δ 0 Eq P Set.univ d θ c.hidden
        (blend (.refl _) c π₀ π) (blend (.refl _) c B.side χ) τ χ (∑ g, Ledger.amounts B D g)
        (∑ g, Ledger.weights B D g) Q A₀ ((Ledger.chain B U D l₀).trans A₀) := by
  have v := (b.observe (fun _ _ => ⟨rfl,rfl⟩) g
    (fun x => ⟨x,fun _ => rfl⟩) (confined_id _ ∅) (Set.empty_disjoint _) κ.first).1
  obtain ⟨l,n,y,u⟩ := record_offers r s v (h.hinged b.clean.build z.odd o π₀)
    (fun i _ g w => (h.hidden i).mpr ⟨g,w⟩) f
  have all := f.filled.all z h
  subst S₀
  have eq := z.reorder n a (fun g => by rw [← List.mem_toFinset,← List.mem_toFinset (l:=l₀),t]; exact congrArg (g ∈ ·) all |>.to_iff)
  rw [all,eq,coe_univ] at u
  exact u


end NR53.Wedge.Spin.Deferred.Nested

