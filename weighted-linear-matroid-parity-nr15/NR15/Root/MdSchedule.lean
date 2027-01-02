import NR15.Root.MdRide
import NR15.Root.MdAssemble
import NR53.WideLabTrialFinish

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Nested
open Matrix Finset Module Skew
variable {F I : Type} [Field F] [Fintype I] [DecidableEq I]
local notation "D" => Ext F (I → F)
local notation "Op" => Ext F (I → F) ≃ₗ[F] Ext F (I → F)
local notation "Iso" => (I → F) ≃ₗ[F] (I → F)
variable {p s q t : I → ℤ} {L : Set I} {a b i j k : I}
  {w d l : ℤ} {x y : Ext F (I → F)}
  {B G C H : Ext F (I → F) ≃ₗ[F] Ext F (I → F)} {A Z : Form F (I → F)}
  {v : I → F} {P : FamilyOut F I}
variable {X Y : List I} {E T R U : Ext F (I → F) ≃ₗ[F] Ext F (I → F)} {h : v a = 1}
  {δ : I → F}

variable {ρ ρ' φ : I → I} {α β : Upper I} {r : Bool} {π σ π' σ' p' s' u t' : I → ℤ}
  {J Ω Ω' : Set I} {γ ξ γ' ξ' : ℤ} {Z₀ Z₁ : List I}
  {A₀ A₁ C₀ C₁ : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
  {Q P' Q' : FamilyOut F I}

open Replace.Adaptive
open scoped Classical
variable [DecidableEq F] {τ : Session F I} {o o' : ℕ} {Δ : Set I} {grades : ℕ → ℤ}

open Wedge.Recover
variable {V₀ R₀ : Type} [Fintype V₀] [DecidableEq V₀] [DecidableEq R₀]
  {signs : I → R₀ → Prop} {Θ : V₀ → Tagged F I R₀} {S₀ : Set V₀}
  {Λ : Set I} {a₀ : Spin.Structure I}

theorem real_replacement
    (r : Deferred.Replacement a₀ Ω π σ p s γ ξ Q A₀ x Z₀ q t P A₁ B E X) :
    Replacement (.real a₀) ρ ρ Ω π σ p s γ ξ Q A₀ x Z₀ q t P A₁ B E X :=
  ⟨.real r.build,r.shade,r.away,r.step,r.link,r.onto,r.pairs,r.hidden,r.price,r.balance⟩

theorem real_tracked
    (r : Deferred.Tracked a₀ Ω π σ p s γ ξ Q A₀ Λ x y) :
    Tracked (.real a₀) ρ Ω π σ p s γ ξ Q A₀ Λ x y := by
  obtain ⟨⟨a,b,c,d,e,f⟩,m⟩ := r
  refine ⟨⟨a,b,c,d,e,fun u => ?_⟩,m⟩
  obtain ⟨X,q,t,P,A₁,B,E,Z,h⟩ := f u
  exact ⟨_,_,_,_,_,_,_,_,_,real_replacement h⟩

theorem real_booked
    (r : Deferred.Booked τ grades Δ o signs Θ S₀ a₀ Ω π σ p s γ ξ Q A₀ A₁) :
    Booked τ grades Δ o signs Θ S₀ (.real a₀) ρ Ω π σ p s γ ξ Q A₀ A₁ := by
  refine ⟨⟨r.base.valid,r.base.physical,r.base.confined,?_⟩,?_⟩
  · intro J y a b
    obtain ⟨on,x,z,v,w⟩ := r.base.sound a b
    exact ⟨on,x,z,v,real_tracked w⟩
  intro J y a b
  obtain ⟨on,x,z,v,w⟩ := r.sound a b
  refine ⟨on,x,z,v,real_tracked w.tracked,?_⟩
  intro nz sel C₀ pre start
  obtain ⟨Z₀,q,t,P,A₂,B,E,X,c,h,u⟩ := w.make nz sel pre start
  exact ⟨ρ,Z₀,q,t,P,A₂,B,E,X,real_replacement c,h,.real u.tape,u.balance,u.shows,u.marks⟩

end NR53.Wedge.Spin.Deferred.Nested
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
theorem Fills.closed (f : Fills Γ c d S₀)
    (z : Storage B D θ π₀ Γ U P)
    (h : Ledger.Complete (.refl _) B c) : ClosedCuts (.refl _) B c.zone S₀ := by
  constructor
  · intro g m i p
    apply c.hidden_subset
    apply f.subset m
    rw [z.zone]
    exact p
  intro i p g y
  obtain ⟨k,u,b⟩ := f.complete (h i p g y)
  rw [z.zone] at b
  by_contra j
  exact Set.disjoint_left.mp (B.apart g k (show g ≠ k from by rintro rfl;exact j u)) y b

def Sources (_z : Storage B D θ π₀ Γ U P)
    (κ : Archive F (Fin m)) (π₁ χ₂ : Fin m → ℤ) (H : Form F (Fin m → F))
    (top : ℕ → ℕ) (r₃ : Session F (Fin m)) (r₄ : ℕ → ℤ) (Δ : Set (Fin m)) :=
  ∀ ⦃o Λ π p s l j v A₀⦄, Probe κ π₁ χ₂ (physical H) o Λ π p s l j v A₀ →
    Spin A₀ → Confined A₀ Λ → j ∈ Λ →
    ∀ ⦃l₀⦄, List.Nodup l₀ → ClosedCuts (.refl _) B Λ l₀.toFinset →
    Redo r₃ r₄ Δ (top o) Λ (p j) (s j) l j ((Ledger.chain B U D l₀).trans A₀)

inductive Schedule (Γ : V → Upper (Fin m)) (top : ℕ → ℕ)
    (bottom : V → ℕ) (time : V → ℤ) :
    ℕ → ℕ → Upper (Fin m) → Upper (Fin m) → Finset V → Prop
  | real {o idx : ℕ} {a : Spin.Structure (Fin m)}
      (u : ∀ j < a.nodes, top (o+j) = idx+j) :
      Schedule Γ top bottom time o idx (.real a) (.real a) ∅
  | cut {o idx : ℕ} {a : Spin.Structure (Fin m)} {l : ℤ} {g : V}
      (v : a.zone = (Γ g).zone) (h : bottom g = idx) (u : time g = l) :
      Schedule Γ top bottom time o idx (.cut l a) (.rise l (Γ g)) {g}
  | merge {o idx : ℕ} {c d : Upper (Fin m)}
      {a b : Upper (Fin m)} {S T : Finset V}
      (u : Schedule Γ top bottom time o idx c a S)
      (v : Schedule Γ top bottom time (o+c.nodes) (idx+a.nodes) d b T)
      (sep : Disjoint S T) :
      Schedule Γ top bottom time o idx (.merge c d) (.merge a b) (S ∪ T)
  | rise {o idx : ℕ} {c : Upper (Fin m)} {a : Upper (Fin m)}
      {l : ℤ} {S : Finset V}
      (u : Schedule Γ top bottom time o idx c a S) (v : top (o+c.nodes) = idx+a.nodes) :
      Schedule Γ top bottom time o idx (.rise l c) (.rise l a) S

theorem Schedule.filled (d₀ : Schedule Γ top bottom time o₀ idx c d S₀) :
    Fills Γ c d S₀ := by
  induction d₀ with
  | real => exact .real _
  | cut e => exact .cut e
  | merge _ _ d h g => exact .merge h g d
  | rise _ _ h => exact .rise h

/-! The lower tree includes exactly one delayed operator and the positive stretch over the current pin. -/
def Sinks (_z : Storage B D θ π₀ Γ U P)
    (bottom : V → ℕ) (time : V → ℤ)
    (r₃ : Session F (Fin m)) (r₄ : ℕ → ℤ) (Δ : Set (Fin m)) :=
  ∀ g, 0 < time g →
    let a := B.axis g
    let b := (D g).pin
    let p := B.price g
    let s := B.side
    let v := stretch (edge a b p) b (time g)
    let u := edge a b s
    Booked r₃ r₄ Δ (bottom g) Eq P {g}
      (.rise (time g) (Γ g)) θ (Γ g).zone (π₀) s v u (gap a b p) (gap a b s)
      (leaf F v u b (Γ g).zone) (LinearEquiv.refl F _) ((U g).trans ((D g).op a))

def Compiled (_z : Storage B D θ π₀ Γ U P)
    (r₃ : Session F (Fin m)) (r₄ : ℕ → ℤ) (Δ : Set (Fin m)) (idx : ℕ)
    (c : Upper (Fin m)) (β : Upper (Fin m)) (S : Finset V)
    (π₁ χ₂ τ χ : Fin m → ℤ) (Q : FamilyOut F (Fin m)) (A₀ : Op) :=
  ∃ l : List V, l.Nodup ∧ l.toFinset = S ∧
    Booked r₃ r₄ Δ idx Eq P (↑S : Set V)
      β θ c.hidden π₁ χ₂ τ χ (∑ g ∈ S, Ledger.amounts B D g) (∑ g ∈ S, Ledger.weights B D g)
      Q A₀ ((Ledger.chain B U D l).trans A₀)

theorem Compiled.rise {v : Fin m → F} {t : v j₀ = 1}
    (u : Compiled z r₃ r₄ Δ idx c d S₀ π₁ χ₂ τ χ Q A₀)
    (o : ∀ i, χ₂ i % 2 = 1) (y : ∀ i, χ i % 2 = 1)
    (f : Fills Γ c d S₀) (m' : Ledger.Complete (.refl _) B c)
    (b : 0 < l) (pin : j₀ ∈ c.zone) (g : Legal τ χ H) (w : Allowed τ χ j₀ v)
    (co : Confined A₀ c.zone) (sp : Spin A₀)
    (off : Confined (liftAt H j₀ v t) c.zone)
    (a : Realizes (stretch τ j₀ l) χ (installed Q τ H j₀ v) (stars F j₀ c.zone))
    {K : Form F (Fin m → F)}
    (r : Sources z κ p₂ s₂ K top r₃ r₄ Δ)
    (d₀ : Probe κ p₂ s₂ (physical K) o₀ c.zone π τ χ l j₀ v (A₀.trans (liftAt H j₀ v t)))
    (e₀ : top o₀ = idx + d.nodes) :
    Compiled z r₃ r₄ Δ idx (.rise l c) (.rise l d) S₀ π₁ χ₂ (stretch τ j₀ l) χ
      (installed Q τ H j₀ v) (A₀.trans (liftAt H j₀ v t)) := by
  obtain ⟨k,n,q,v⟩ := u
  have test := r d₀ (sp.chain (lift_spin _ _ _ _)) (co.thenOp off) pin n (q.symm ▸ f.closed z m')
  rw [e₀,f.zone] at test
  rw [f.zone] at pin off a
  exact ⟨k,n,q,v.high o y b pin g w off a test⟩

theorem Compiled.adjust
    (u : Compiled z r₃ r₄ Δ idx c d S₀ π₁ χ₂ τ χ Q A₀)
    (o : ∀ i, χ₂ i % 2 = 1) (y : ∀ i, χ i % 2 = 1)
    (f : Fills Γ c d S₀) (w : ∀ i ∈ c.zone, τ i = p₂ i ∧ χ i = s₂ i) :
    Compiled z r₃ r₄ Δ idx c d S₀ π₁ χ₂ p₂ s₂ Q A₀ := by
  obtain ⟨l,n,m,r⟩ := u
  rw [f.zone] at w
  exact ⟨l,n,m,r.adjust o y (fun i t => ⟨rfl,rfl,w i t⟩)⟩

/-! A disjoint union concatenates the two lower chains in postorder. -/
set_option maxHeartbeats 780000 in
theorem Compiled.join (g : Fills Γ c d S₀) (h : Fills Γ a₁ a₂ S₁)
    (u : Compiled z r₃ r₄ Δ idx c d S₀ π₁ χ₂ τ χ Q A₀)
    (v : Compiled z r₃ r₄ Δ (idx+d.nodes) a₁ a₂ S₁ π₁ χ₂ τ χ Q' A₁)
    (sep : Disjoint c.zone a₁.zone) (f : Confined A₀ c.zone)
    (o : ∀ i, χ₂ i % 2 = 1) (y : ∀ i, χ i % 2 = 1) :
    Compiled z r₃ r₄ Δ idx (.merge c a₁) (.merge d a₂) (S₀ ∪ S₁) π₁ χ₂ τ χ (combine Q Q') (A₀.trans A₁) := by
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
theorem Compiled.cut (r : Sinks z bottom time r₃ r₄ Δ)
    (v₀ : β.zone = (Γ g).zone) (b₀ : bottom g = idx) (d : time g = l)
    (h : Hinged (.refl _) B D (.cut l β) ρ π χ π₀ π₁ χ₂)
    (y : 0 < l) (u : j₀ ∈ β.zone) (a : ∀ i ∈ β.zone, ρ i = j₀)
    (b : ∀ i ∈ β.zone, π i = τ i) :
    Compiled z r₃ r₄ Δ idx (.cut l β) (.rise l (Γ g)) {g} π₁ χ₂ τ χ (leaf F τ χ j₀ β.zone) (LinearEquiv.refl F _) := by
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

/-! Unmarked real subtrees use the same test at every raised branch with an empty list of virtual positions. -/
set_option maxHeartbeats 1200000 in
theorem Sources.real
    (r : Sources z κ π₁ χ₂ H top r₃ r₄ Δ)
    (c : Spin.Kept (Probe κ π₁ χ₂ (physical H)) r₀ o₀ β π τ χ Q A₀)
    (u : ∀ i, χ i % 2 = 1) (none : ClosedCuts (.refl _) B β.zone ∅)
    (f : ∀ j < β.nodes, top (o₀+j) = idx+j) :
    Deferred.Booked r₃ r₄ Δ idx Eq P ∅ β ∅ π χ τ χ 0 0 Q A₀ A₀ := by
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
theorem compile_offers
    (r : Sources z κ p₂ s₂ H top r₃ r₄ Δ)
    (s : Sinks z bottom time r₃ r₄ Δ)
    (b : Upper.Kept (Probe κ p₂ s₂ (physical H)) r₀ o₀ c ρ π τ χ Q A₀)
    (h : Hinged (.refl _) B D c ρ π χ π₀ π₁ χ₂)
    (y : Ledger.Complete (.refl _) B c)
    (f : Schedule Γ top bottom time o₀ idx c d S₀) :
    Compiled z r₃ r₄ Δ idx c d S₀ π₁ χ₂ τ χ Q A₀ := by
  induction b generalizing idx d S₀ with
  | real b =>
    cases f with
    | real t =>
      refine ⟨[],by simp,rfl,?_⟩
      rw [sum_empty,sum_empty,coe_empty]
      exact (real_booked (r.real b h.sign ((Fills.real _).closed z y) t)).adjust h.sign h.sign
        (fun i t => by
          obtain ⟨u,w⟩ := h.ordinary i t (by simp [Upper.hidden])
          exact ⟨u.symm,w.symm,rfl,rfl⟩)
  | cut a b q t _ =>
    cases f with
    | cut m e d => exact Compiled.cut s m e d h a b q t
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
      exact Compiled.join f.filled g.filled (x (h.first sep) a f)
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
theorem Storage.finish (z : Storage B D θ π₀ Γ U P)
    (h : Synced (.refl _) B D c ρ π χ)
    (b : Upper.Kept κ.Known r₀ 0 c ρ π τ χ Q A₀)
    (g : FitsInside c.full A₀ (physical H))
    (o : ∀ i, χ i % 2 = 1) (a : l₀.Nodup) (t : l₀.toFinset = univ)
    (r : Sources z κ π χ H top r₃ r₄ Δ)
    (s : Sinks z bottom time r₃ r₄ Δ)
    (f : Schedule Γ top bottom time 0 0 c d S₀) :
      Booked r₃ r₄ Δ 0 Eq P Set.univ d θ c.hidden
        (blend (.refl _) c π₀ π) (blend (.refl _) c B.side χ) τ χ (∑ g, Ledger.amounts B D g)
        (∑ g, Ledger.weights B D g) Q A₀ ((Ledger.chain B U D l₀).trans A₀) := by
  have v := (b.observe (fun _ _ => ⟨rfl,rfl⟩) g
    (fun x => ⟨x,fun _ => rfl⟩) (confined_id _ ∅) (Set.empty_disjoint _) κ.first).1
  obtain ⟨l,n,y,u⟩ := compile_offers r s v (h.hinged b.clean.build z.odd o π₀)
    (fun i _ g w => (h.hidden i).mpr ⟨g,w⟩) f
  have all := f.filled.all z h
  subst S₀
  have eq := z.reorder n a (fun g => by rw [← List.mem_toFinset,← List.mem_toFinset (l:=l₀),t]; exact congrArg (g ∈ ·) all |>.to_iff)
  rw [all,eq,coe_univ] at u
  exact u


end NR53.Wedge.Spin.Deferred.Nested
