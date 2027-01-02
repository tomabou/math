import NR15.Tier.ZeEcho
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


variable {κ : Archive F (Fin n)} {o : ℕ}


open scoped Classical
variable {slot : V → ℕ} {time : V → ℤ}



variable {cards : V → Ticket F n} {a₀ : Ticket F n}
variable {O : V → FamilyOut F (Fin n)}


variable {μ : Archive F (Fin n)} {f : ℕ → ℕ} {i : ℕ}



variable {start : V → ℕ} {C : Matrix (Fin n) (Fin n) F}


variable {J : Set (Fin n)}
open Replace.Adaptive

def Directed (z : ℕ → Form F (Fin n → F)) (κ : Archive F (Fin n)) (o : ℕ) (c : Upper (Fin n)) (θ : Fin n → Fin n)
    (π χ : Fin n → ℤ) (l : ℤ) (q : Ticket F n) :=
  ∃ (P : FamilyOut F (Fin n)) (G : Op) (A : Form F (Fin n → F)) (v : Fin n → F)
    (h : v q.axis = 1),
      Upper.Routed κ (κ.Readout z) true o c θ π q.price χ P G ∧
      0 < l ∧ q.axis ∈ c.zone ∧ Allowed q.price χ q.axis v ∧ Legal q.price χ A ∧
      (∀ i ∉ c.zone, A.val (axis F i) = 0) ∧
      (∀ i k, c.full.together i k → A.val (axis F i) (axis F k) = 0) ∧
      (∀ i ∉ c.zone, v i = 0) ∧
      (∀ i, v i ≠ 0 → q.price i - q.price q.axis < 2*l) ∧
      (∀ m : ℤ, 0 < m → Realizes (stretch q.price q.axis m) χ
        (installed P q.price A q.axis v) (stars F q.axis c.zone)) ∧
      κ.Known (o+c.nodes) c.zone π q.price χ l q.axis v (G.trans (liftAt A q.axis v h)) ∧
      κ.Readout z (o+c.nodes) c.zone A ∧
      q.core = installed P q.price A q.axis v ∧ q.operator = G.trans (liftAt A q.axis v h)


variable {z : ℕ → Form F (Fin n → F)}

set_option maxHeartbeats 1200000 in
theorem Silent.direct
    (e : Silent μ θ π χ Γ start time cards o c S₀ Q A₀)
    (u : Freeze Γ time cards π π₁ ρ) (odd : ∀ i, χ i % 2 = 1)
    (f : μ.Follows z) (d : μ.Fresh o c.zone) (a : Blank c.full H)
    (m : μ.Agrees o (z o) (forestForm H A₀))
    (r : ∀ k, o+c.nodes ≤ k → k < μ.count → ∀ i ∈ c.zone, ¬μ.zone k i)
    (v : g ∈ S₀) :
    Directed z μ (start g) (Γ g) θ π χ (time g) (cards g) ∧
      μ.Fresh (start g) (Γ g).zone ∧
      ∀ k, start g+(Γ g).nodes < k → k < μ.count → ∀ i ∈ (Γ g).zone, ¬μ.zone k i := by
  induction e generalizing H with
  | void => simp at v
  | chosen j b =>
    obtain rfl := mem_singleton.mp v
    obtain ⟨P,G,A,x,h,m₀,l,t,al,leg,off,cross,small,half,all,req,ep,eg⟩ := b
    rw [eg,forest_chain _ _ (lift_spin _ _ _ _) (isolated (h:=h) t off small).one,forest_lift] at m
    obtain ⟨b,c⟩ := m₀.walk f d (a.down t x cross) m
    have q := m₀.taped.read_node d a t cross c
    rw [Upper.nodes,← Nat.add_assoc] at r
    exact ⟨⟨_,_,_,_,_,b,l,t,al,leg,off,cross,small,half,all,req,q,ep,eg⟩,d,r⟩
  | @merge o c d₀ S T P Q G H₀ left right _ sep x y =>
    have e₀ := left.kept u odd
    have e₁ := right.kept u odd
    rw [forest_chain _ _ e₁.taped.built.operator e₁.taped.built.confined.one] at m
    have blank := Upper.blank_left (α:=c.full) a sep e₁.taped.built
    rw [Upper.nodes,← Nat.add_assoc] at r
    rcases mem_union.mp v with p|p
    · refine x (d.sub Set.subset_union_left) blank m ?_ p
      intro k h b i v w
      rcases lt_or_ge k (o+c.nodes+d₀.nodes) with t|t
      · exact Set.disjoint_left.mp sep v (e₁.taped.span.inside _ h t _ w)
      exact r _ t b _ (.inl v) w
    obtain ⟨_,b⟩ := e₀.walk f (d.sub Set.subset_union_left) blank m
    exact y (d.next sep e₀.taped.span) (fun _ _ h => a _ _ (.inr h)) b
      (fun _ t k i h => r _ t k i (.inr h)) p

end NR53.Wedge.Spin.Deferred.Nested

