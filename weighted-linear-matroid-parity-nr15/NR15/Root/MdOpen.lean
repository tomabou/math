import NR15.Root.MdCase
import NR15.Root.MdWalk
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

def Opened (μ : Archive F (Fin n)) (i : ℕ) (c : Upper (Fin n)) (ρ : Fin n → Fin n)
    (π₁ τ χ : Fin n → ℤ) (Q : FamilyOut F (Fin n)) (A₀ : Op)
    (B : Base V n) (cards : V → Ticket F n) (S₀ : Finset V) :=
  ∃ (P : FamilyOut F (Fin n)) (G : Op) (l : List V),
    Upper.Kept μ.Known true i c ρ π₁ τ χ P G ∧
    generatedBy Q = generatedBy P ∧ l.Nodup ∧ l.toFinset = S₀ ∧
    A₀ = (Ledger.chain B (fun g => (cards g).operator) (starter F B) l).trans G

theorem Opened.join
    (w : Opened μ i c ρ π₁ τ χ Q A₀ B cards S₀)
    (x : Opened μ (i+c.nodes) a₁ ρ π₁ τ χ Q' A₁ B cards S₁)
    (z : Storage B (starter F B) θ π Γ (fun g => (cards g).operator) P)
    (h : Fills Γ a₁ a₂ S₁) (d : Disjoint S₀ S₁) (y : Disjoint c.zone a₁.zone) :
    Opened μ i (.merge c a₁) ρ π₁ τ χ (combine Q Q') (A₀.trans A₁) B cards (S₀ ∪ S₁) := by
  obtain ⟨P₁,G,l,r,p,m,t,e⟩ := w
  obtain ⟨P₂,H,k,u,q,n,s,f⟩ := x
  refine ⟨_,_,l++k,.merge r u y,Spin.combine_same p q,?_,by rw [List.toFinset_append,t,s],?_⟩
  · apply List.nodup_append.mpr
    refine ⟨m,n,?_⟩
    intro i p j q a
    subst j
    exact Finset.disjoint_left.mp d (t ▸ List.mem_toFinset.mpr p) (s ▸ List.mem_toFinset.mpr q)
  rw [e,f,z.factor h s y r.clean.build.confined]

theorem Opened.high {j : Fin n} {v : Fin n → F} {h : v j = 1}
    (w : Opened μ i c ρ π₁ τ χ Q A₀ B cards S₀) (odd : ∀ i, χ i % 2 = 1)
    (pos : 0 < l) (pin : j ∈ c.zone) (al : Allowed τ χ j v) (legal : Legal τ χ H)
    (off : ∀ i ∉ c.zone, H.val (axis F i) = 0)
    (cross : ∀ i k, c.full.together i k → H.val (axis F i) (axis F k) = 0)
    (sm : ∀ i ∉ c.zone, v i = 0)
    (half : ∀ i, v i ≠ 0 → τ i - τ j < 2*l)
    (all : ∀ m : ℤ, 0 < m → Realizes (stretch τ j m) χ
      (installed Q τ H j v) (stars F j c.zone))
    (entry : μ.Known (i+c.nodes) c.zone π τ χ l j v (A₀.trans (liftAt H j v h)))
    (q : ∀ i ∈ c.zone, p₂ i = stretch τ j l i) :
    Opened μ i (.rise l c) ρ π₁ p₂ χ (installed Q τ H j v)
      (A₀.trans (liftAt H j v h)) B cards S₀ := by
  obtain ⟨P,G,l₀,r,a,b,f,e⟩ := w
  have g : Upper.Kept μ.Known true i (.rise l c) ρ π₁ (stretch τ j l) χ
      (installed P τ H j v) (G.trans (liftAt H j v h)) :=
    .raise r pos pin al legal off cross sm (fun _ => half)
      (fun m t => Spin.realize_same a r.clean.build.good.sound odd legal al t (all m t))
      ⟨entry.valid,entry.area,entry.time,entry.base,entry.pin,entry.row⟩
  exact ⟨_,_,l₀,.adjust g odd (fun i t => ⟨rfl,(q i t).symm,rfl,rfl⟩),
    Spin.raise_same a,b,f,by rw [e];rfl⟩

set_option maxHeartbeats 1200000 in
theorem Locked.active
    (a : Locked κ θ π χ Γ slot time cards o c d S₀ τ Q A₀)
    (z : Storage B (starter F B) θ π Γ (fun g => (cards g).operator) P)
    (h : Freeze Γ time cards π π₁ ρ)
    (ordinary : ∀ i ∈ c.zone, i ∉ c.hidden → π₁ i = π i)
    (odd : ∀ i, χ i % 2 = 1) (u : Walk κ μ Γ slot S₀ o d.nodes f) :
    Opened μ (f o) c ρ π₁ τ χ Q A₀ B cards S₀ := by
  induction a with
  | plain a =>
    refine ⟨_,_,[],.real (.adjust (relocate a u.run.2) odd ?_),rfl,List.nodup_nil,rfl,rfl⟩
    exact fun i q => ⟨(ordinary i q (fun e => e.elim)).symm,rfl,rfl⟩
  | @freeze o g key t τ e =>
    obtain ⟨P,G,A,v,k,b,pos,pin,al,leg,off,cross,sm,half,all,_,core,_⟩ := t
    have fresh : Upper.Kept μ.Known true (f o) (.cut (time g) (Γ g).full)
        ρ π₁ τ χ (leaf F τ χ (cards g).axis (Γ g).zone) (LinearEquiv.refl _ _) :=
      .cut pos pin (h.name g) (fun i q => (h.visible g i q).trans (e i q).symm) odd
    refine ⟨_,_,[g],fresh,?_,by simp,by simp,?_⟩
    · rw [core,generatedBy,generatedBy,(all _ pos).span,leaf_set]
    rw [Ledger.chain,Ledger.chain]
    change _ = (((cards g).operator.trans
      (bundle (B.axis g) (B.axis g) (LinearEquiv.refl _ _) (emptyForm F _))).trans _).trans _
    rw [bundle_start]
    rfl
  | @merge o d₁ d₂ c₁ c₂ _ _ _ _ _ _ _ p q w sep a b =>
    have e := p.layout
    have v := q.layout
    rw [Upper.nodes] at u
    obtain ⟨u,f⟩ := u.children e v
    rw [← e.filling.zone,← v.filling.zone] at sep
    refine (a ?_ u).join ?_ z v.filling w sep
    · intro i x y
      exact ordinary i (.inl x)
        (fun m => m.elim y (fun r => Set.disjoint_left.mp sep x (c₂.hidden_subset r)))
    rw [← e.offset u]
    refine b ?_ f
    intro i x y
    exact ordinary i (.inr x)
      (fun m => m.elim (fun r => Set.disjoint_left.mp sep.symm x (c₁.hidden_subset r)) y)
  | @rise o c d S l p t j P G A v k q pos pin al leg off cross sm half all ent eq a =>
    rw [Upper.nodes] at u
    obtain ⟨u,_,m⟩ := u.last q.layout
    have y := m ent
    have g := q.layout.filling.zone
    rw [← g] at pin off sm all eq y
    rw [← q.layout.same] at cross
    rw [q.layout.offset u] at y
    exact (a ordinary u).high odd pos pin al leg off cross sm half all y eq

end NR53.Wedge.Spin.Deferred.Nested
