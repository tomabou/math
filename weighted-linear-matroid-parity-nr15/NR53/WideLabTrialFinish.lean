import NR53.WideLabTrialSignals

/-! The assembled child and the transported test yield the next positive node. -/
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
open Circuit
variable {Y₀ : Type} [Fintype Y₀] [DecidableEq Y₀]
  {ε : Fin m ↪ Y₀} {slots : Slots V ε}
variable {ε₀ : Fin n ↪ Y₀} {slots₀ : Slots V ε₀}
variable {Λ : Set (Fin m)} {j₃ : Y₀} {K : Form F (Y₀ → F)}
  {g₀ : Fin m → F} {f₀ : Dual F (Y₀ → F)}
  {r₃ : Session F (Fin m)} {r₄ : ℕ → ℤ} {Δ : Set (Fin m)} {idx : ℕ}
variable {κ : Archive F (Fin m)} {top : ℕ → ℕ} {bottom : V → ℕ} {time : V → ℤ}
  {o₀ : ℕ} {v₁ : Fin m → F}
  {w₁ w₂ : ℤ}

theorem Assembled.rise {v : Fin m → F} {t : v j₀ = 1}
    (u : Assembled z r₃ r₄ Δ idx c β S₀ π₁ χ₂ τ χ Q A₀)
    (o : ∀ i, χ₂ i % 2 = 1) (y : ∀ i, χ i % 2 = 1)
    (f : Filled Γ c β S₀) (m' : Complete e B c)
    (b : 0 < l) (pin : j₀ ∈ c.zone) (g : Legal τ χ H) (w : Allowed τ χ j₀ v)
    (co : Confined A₀ c.zone) (sp : Spin A₀)
    (off : Confined (liftAt H j₀ v t) c.zone)
    (a : Realizes (stretch τ j₀ l) χ (installed Q τ H j₀ v) (stars F j₀ c.zone))
    {K : Form F (Fin m → F)}
    (r : UpperAnswers z κ p₂ s₂ K top r₃ r₄ Δ)
    (d : Probe κ p₂ s₂ (physical K) o₀ c.zone π τ χ l j₀ v (A₀.trans (liftAt H j₀ v t)))
    (e₀ : top o₀ = idx + β.nodes) :
    Assembled z r₃ r₄ Δ idx (.rise l c) (.stretchBy l β) S₀ π₁ χ₂ (stretch τ j₀ l) χ
      (installed Q τ H j₀ v) (A₀.trans (liftAt H j₀ v t)) := by
  obtain ⟨k,n,q,v⟩ := u
  have test := r d (sp.chain (lift_spin _ _ _ _)) (co.thenOp off) pin n (q.symm ▸ f.closed z m')
  rw [e₀,f.zone] at test
  rw [f.zone] at pin off a
  exact ⟨k,n,q,v.high o y b pin g w off a test⟩

theorem Assembled.adjust
    (u : Assembled z r₃ r₄ Δ idx c β S₀ π₁ χ₂ τ χ Q A₀)
    (o : ∀ i, χ₂ i % 2 = 1) (y : ∀ i, χ i % 2 = 1)
    (f : Filled Γ c β S₀) (w : ∀ i ∈ c.zone, τ i = p₂ i ∧ χ i = s₂ i) :
    Assembled z r₃ r₄ Δ idx c β S₀ π₁ χ₂ p₂ s₂ Q A₀ := by
  obtain ⟨l,n,m,r⟩ := u
  rw [f.zone] at w
  exact ⟨l,n,m,r.adjust o y (fun i t => ⟨rfl,rfl,w i t⟩)⟩

/-! A disjoint union concatenates the two lower chains in postorder. -/
set_option maxHeartbeats 780000 in
theorem Assembled.join (g : Filled Γ c β S₀) (h : Filled Γ a₁ a₂ S₁)
    (u : Assembled z r₃ r₄ Δ idx c β S₀ π₁ χ₂ τ χ Q A₀)
    (v : Assembled z r₃ r₄ Δ (idx+β.nodes) a₁ a₂ S₁ π₁ χ₂ τ χ Q' A₁)
    (sep : Disjoint c.zone a₁.zone) (f : Confined A₀ c.zone)
    (o : ∀ i, χ₂ i % 2 = 1) (y : ∀ i, χ i % 2 = 1) :
    Assembled z r₃ r₄ Δ idx (.merge c a₁) (.merge β a₂) (S₀ ∪ S₁) π₁ χ₂ τ χ (combine Q Q') (A₀.trans A₁) := by
  obtain ⟨l,n,t,r⟩ := u
  obtain ⟨k,m,w,s⟩ := v
  have d := g.disjoint h z sep
  refine ⟨l++k,?_,by rw [List.toFinset_append,t,w],?_⟩
  · apply List.nodup_append.mpr
    refine ⟨n,m,?_⟩
    intro i p j q e
    subst j
    exact Finset.disjoint_left.mp d (t ▸ List.mem_toFinset.mpr p) (w ▸ List.mem_toFinset.mpr q)
  rw [sum_union d,sum_union d,coe_union,z.factor h w sep f]
  have u : Disjoint β.zone a₂.zone := by rw [← g.zone,← h.zone];exact sep
  exact r.join s (Set.disjoint_left.mpr fun _ a b => Finset.disjoint_left.mp d a b) u o y

/-! A virtual boundary uses its old address and its current length. -/
set_option maxHeartbeats 1100000 in
theorem Assembled.cut (r : LowerAnswers z bottom time r₃ r₄ Δ)
    (v₀ : β.zone = (Γ g).zone) (b₀ : bottom g = idx) (d : time g = l)
    (h : Hinged e B D (.cut l β) ρ π χ π₀ π₁ χ₂)
    (y : 0 < l) (u : j₀ ∈ β.zone) (a : ∀ i ∈ β.zone, ρ i = j₀)
    (b : ∀ i ∈ β.zone, π i = τ i) :
    Assembled z r₃ r₄ Δ idx (.cut l β) (.stretchBy l (Γ g)) {g} π₁ χ₂ τ χ (leaf F τ χ j₀ β.zone) (LinearEquiv.refl F _) := by
  obtain ⟨g',v⟩ := h.covered l β ⟨rfl,rfl⟩
  have eq : β.zone = (Γ g').zone := by
    rw [z.zone]
    exact Set.ext (fun i => (v.zone i).symm)
  have gg : g' = g := by
    have n : j₀ ∈ (Γ g).zone := v₀ ▸ u
    rw [z.zone] at n
    exact B.eq ((v.zone j₀).mpr u) n
  subst g'
  have j : j₀ = (δ₀ g).pin := e.injective (by
    rw [← (z.both g).pin,← v.pin j₀ u,a j₀ u])
  let p := stretch (edge (j₁ g) (δ₀ g).pin (B.price g ∘ e)) (δ₀ g).pin l
  let s := edge (j₁ g) (δ₀ g).pin (B.side ∘ e)
  have price (i) (m : i ∈ β.zone) : p i = τ i := by
    have t := v.fee i m
    rw [z.entry,(z.both g).pin] at t
    rw [← b i m,t]
    change p i = (stretch (edge (e (j₁ g)) (e (δ₀ g).pin) (B.price g)) (e (δ₀ g).pin) l ∘ e) i
    rw [stretch_at,edge_at]
  have color (i) (m : i ∈ β.zone) : s i = χ i := by
    rw [v.hue i m,z.entry,(z.both g).pin]
    change s i = (edge (e (j₁ g)) (e (δ₀ g).pin) B.side ∘ e) i
    rw [edge_at]
  refine ⟨[g],by simp,by simp,?_⟩
  rw [sum_singleton,sum_singleton,coe_singleton,amounts,weights,z.entry,(z.both g).pin,
    gap_at,gap_at,Upper.hidden,← leaf_change u price color,j,eq]
  have o : ∀ i, (B.side ∘ e) i % 2 = 1 := fun i => z.original.odd (e i)
  have step := r g (d.symm ▸ y)
  dsimp only at step
  rw [d,b₀] at step
  apply step.adjust o (edge_odd o _ _)
  intro i v
  have m : i ∈ β.zone := eq.symm ▸ (show i ∈ (Γ g).zone from v)
  exact ⟨(h.enclave i m).1.symm,(h.enclave i m).2.symm,price i m,color i m⟩

/-! Unmarked real subtrees use the same test at every raised branch with an empty list of virtual positions. -/
set_option maxHeartbeats 1200000 in
theorem UpperAnswers.real
    (r : UpperAnswers z κ π₁ χ₂ H top r₃ r₄ Δ)
    (c : Spin.Kept (Probe κ π₁ χ₂ (physical H)) r₀ o₀ β π τ χ Q A₀)
    (u : ∀ i, χ i % 2 = 1) (none : ClosedCuts e B β.zone ∅)
    (f : ∀ j < β.nodes, top (o₀+j) = idx+j) :
    Booked r₃ r₄ Δ idx (τ₀ ∘ e) (remnant e B D P) ∅ β ∅ π χ τ χ 0 0 Q A₀ A₀ := by
  induction c generalizing idx with
  | void => exact .ground (r:=false) .void u
  | pair d y m => exact .ground (r:=false) (.pair d y m) u
  | @merge o₀ α β π p s P₀ Q₀ A₀ R l k d ih ik =>
    rw [Spin.Structure.nodes] at f
    have a := ih u ⟨by simp,fun i t => none.cover i (.inl t)⟩
      (fun j t => f j (by omega))
    have b := ik (idx:=idx+α.nodes) u ⟨by simp,fun i t => none.cover i (.inr t)⟩
      (fun j t => by rw [Nat.add_assoc,Nat.add_assoc,f _ (by omega)])
    simpa only [Set.empty_union,zero_add] using a.join b (Set.disjoint_empty _) d u u
  | @raise idx₀ α π p s P₀ A₀ l j v h A d pos m y leg off cross small range valid req ih =>
    rw [Spin.Structure.nodes] at f
    have a := d.clean.built
    have g := isolated (h:=h) m off small
    have test := r req (a.operator.chain (lift_spin _ _ _ _)) (a.confined.thenOp g)
      m (l₀:=[]) List.nodup_nil none
    rw [f _ (by omega)] at test
    exact (ih u none (fun j t => f j (by omega))).high u u pos m leg y g (valid _ pos) test
  | adjust _ o eq ih =>
    exact (ih o none f).adjust o o (fun i m =>
      ⟨(eq i m).1,(eq i m).2.2,(eq i m).2⟩)

/-! Join real subtrees, delayed roots and their ancestors in one price session. -/
set_option maxHeartbeats 1450000 in
theorem assemble
    (r : UpperAnswers z κ p₂ s₂ H top r₃ r₄ Δ)
    (s : LowerAnswers z bottom time r₃ r₄ Δ)
    (b : Upper.Kept (Probe κ p₂ s₂ (physical H)) r₀ o₀ c ρ π τ χ Q A₀)
    (h : Hinged e B D c ρ π χ π₀ π₁ χ₂)
    (y : Complete e B c)
    (f : Sequence Γ top bottom time o₀ idx c β S₀) :
    Assembled z r₃ r₄ Δ idx c β S₀ π₁ χ₂ τ χ Q A₀ := by
  induction b generalizing idx β S₀ with
  | real b =>
    cases f with
    | real t =>
      refine ⟨[],by simp,rfl,?_⟩
      rw [sum_empty,sum_empty,coe_empty]
      exact (r.real b h.sign ((Filled.real _).closed z y) t).adjust h.sign h.sign
        (fun i t => by
          obtain ⟨u,w⟩ := h.ordinary i t (by simp [Upper.hidden])
          exact ⟨u.symm,w.symm,rfl,rfl⟩)
  | cut a b q t _ =>
    cases f with
    | cut m e d => exact Assembled.cut s m e d h a b q t
  | @merge o c d ρ π p s P₀ Q₀ A₀ R l k sep x w =>
    cases f with
    | merge f g _ =>
      have a : Complete e B c := by
        intro i u j t
        exact Or.resolve_right (y i (.inl u) j t)
          (fun a => Set.disjoint_left.mp sep u (d.hidden_subset a))
      have v : Complete e B d := by
        intro i u j t
        exact Or.resolve_left (y i (.inr u) j t)
          (fun a => Set.disjoint_left.mp sep (c.hidden_subset a) u)
      exact Assembled.join f.filled g.filled (x (h.first sep) a f)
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
theorem Shelved.finish (z : Shelved e B D P τ₀ π₀ γ U j₁ δ₀ Γ U₀)
    (h : Synced e B D c ρ π χ)
    (b : Upper.Kept κ.Known r₀ 0 c ρ π τ χ Q A₀)
    (g : FitsInside c.full A₀ (physical H))
    (o : ∀ i, χ i % 2 = 1) (a : l₀.Nodup) (t : l₀.toFinset = univ)
    (r : UpperAnswers z κ π χ H top r₃ r₄ Δ)
    (s : LowerAnswers z bottom time r₃ r₄ Δ)
    (f : Sequence Γ top bottom time 0 0 c β S₀) :
      Booked r₃ r₄ Δ 0 (τ₀ ∘ e) (remnant e B D P) Set.univ β c.hidden
        (blend e c π₀ π) (blend e c B.side χ) τ χ (∑ g, amounts B D g)
        (∑ g, weights B D g) Q A₀ ((chain z.base U₀ δ₀ l₀).trans A₀) := by
  have v := (b.observe (fun _ _ => ⟨rfl,rfl⟩) g
    (fun x => ⟨x,fun _ => rfl⟩) (confined_id _ ∅) (Set.empty_disjoint _) κ.first).1
  obtain ⟨l,n,y,u⟩ := assemble r s v (h.hinged b.clean.build z.original.odd o π₀)
    (fun i _ g w => (h.hidden i).mpr ⟨g,w⟩) f
  have all := f.filled.all z h
  subst S₀
  have eq := z.reorder n a (fun g => by rw [← List.mem_toFinset,← List.mem_toFinset (l:=l₀),t]; exact congrArg (g ∈ ·) all |>.to_iff)
  rw [all,eq,coe_univ] at u
  exact u

end Ledger

end NR53.Wedge.Spin.Deferred
