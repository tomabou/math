import NR15.Root.MdGather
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


structure Ticket (F : Type) [Field F] (n : ℕ) where
  axis : Fin n
  price : Fin n → ℤ
  core : FamilyOut F (Fin n)
  operator : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)

variable {cards more : V → Ticket F n} {a₀ : Ticket F n}

def Lock (κ : Archive F (Fin n)) (o : ℕ) (c : Upper (Fin n)) (θ : Fin n → Fin n)
    (π χ : Fin n → ℤ) (l : ℤ) (q : Ticket F n) :=
  ∃ (P : FamilyOut F (Fin n)) (G : Op) (A : Form F (Fin n → F)) (v : Fin n → F)
    (h : v q.axis = 1),
      Upper.Kept κ.Known true o c θ π q.price χ P G ∧
      0 < l ∧ q.axis ∈ c.zone ∧ Allowed q.price χ q.axis v ∧ Legal q.price χ A ∧
      (∀ i ∉ c.zone, A.val (axis F i) = 0) ∧
      (∀ i k, c.full.together i k → A.val (axis F i) (axis F k) = 0) ∧
      (∀ i ∉ c.zone, v i = 0) ∧
      (∀ i, v i ≠ 0 → q.price i - q.price q.axis < 2*l) ∧
      (∀ m : ℤ, 0 < m → Realizes (stretch q.price q.axis m) χ
        (installed P q.price A q.axis v) (stars F q.axis c.zone)) ∧
      κ.Known (o+c.nodes) c.zone π q.price χ l q.axis v (G.trans (liftAt A q.axis v h)) ∧
      q.core = installed P q.price A q.axis v ∧ q.operator = G.trans (liftAt A q.axis v h)

theorem Lock.pin (a : Lock κ o c θ π χ l a₀) : a₀.axis ∈ c.zone := by
  obtain ⟨_,_,_,_,_,_,_,v,_⟩ := a
  exact v

theorem Lock.kept (a : Lock κ o c θ π χ l a₀) :
    Upper.Kept κ.Known true o (.rise l c) θ π (stretch a₀.price a₀.axis l)
      χ a₀.core a₀.operator := by
  obtain ⟨P,G,A,x,h,u,pos,pin,al,leg,off,cross,sm,half,all,t,e,g⟩ := a
  rw [e,g]
  exact .raise u pos pin al leg off cross sm (fun _ => half) all t

theorem Node.lock (v : Node κ o c θ π τ χ l Q A₀) :
    ∃ q, Lock κ o c θ π χ l q ∧
      (∀ i ∈ c.zone, τ i = stretch q.price q.axis l i) ∧
      Q = q.core ∧ A₀ = q.operator := by
  obtain ⟨p,j,P,G,A,x,h,u,pos,pin,al,leg,off,cross,sm,half,all,t,e,rfl,rfl⟩ := v
  exact ⟨⟨j,p,_,_⟩,⟨P,G,A,x,h,u,pos,pin,al,leg,off,cross,sm,half,all,t,rfl,rfl⟩,e,rfl,rfl⟩

inductive Locked (κ : Archive F (Fin n)) (θ : Fin n → Fin n) (π χ : Fin n → ℤ)
    (Γ : V → Upper (Fin n)) (slot : V → ℕ) (time : V → ℤ) (cards : V → Ticket F n) :
    ℕ → Upper (Fin n) → Upper (Fin n) → Finset V →
    (Fin n → ℤ) → FamilyOut F (Fin n) → Op → Prop
  | plain {o : ℕ} {β : Spin.Structure (Fin n)} {τ : Fin n → ℤ}
      {P : FamilyOut F (Fin n)} {G : Op}
      (u : Spin.Kept κ.Known true o β π τ χ P G) :
      Locked κ θ π χ Γ slot time cards o (.real β) (.real β) ∅ τ P G
  | freeze {o : ℕ} (g : V) (key : slot g = o + (Γ g).nodes)
      (v : Lock κ o (Γ g) θ π χ (time g) (cards g)) {τ : Fin n → ℤ}
      (e : ∀ i ∈ (Γ g).zone, τ i = stretch (cards g).price (cards g).axis (time g) i) :
      Locked κ θ π χ Γ slot time cards o (.cut (time g) (Γ g).full)
        (.rise (time g) (Γ g)) {g} τ (cards g).core (cards g).operator
  | merge {o : ℕ} {d₁ d₂ c₁ c₂ : Upper (Fin n)} {S T : Finset V}
      {τ : Fin n → ℤ} {P Q : FamilyOut F (Fin n)} {G H : Op}
      (left : Locked κ θ π χ Γ slot time cards o c₁ d₁ S τ P G)
      (right : Locked κ θ π χ Γ slot time cards (o+d₁.nodes) c₂ d₂ T τ Q H)
      (apart : Disjoint S T) (sep : Disjoint d₁.zone d₂.zone) :
      Locked κ θ π χ Γ slot time cards o (.merge c₁ c₂) (.merge d₁ d₂) (S ∪ T)
        τ (combine P Q) (G.trans H)
  | rise {o : ℕ} {c d : Upper (Fin n)} {S : Finset V} {l : ℤ}
      {p τ : Fin n → ℤ} {j : Fin n} {P : FamilyOut F (Fin n)} {G : Op}
      {A : Form F (Fin n → F)} {v : Fin n → F} {h : v j = 1}
      (inside : Locked κ θ π χ Γ slot time cards o c d S p P G)
      (pos : 0 < l) (pin : j ∈ d.zone) (allow : Allowed p χ j v) (leg : Legal p χ A)
      (off : ∀ i ∉ d.zone, A.val (axis F i) = 0)
      (cross : ∀ i k, d.full.together i k → A.val (axis F i) (axis F k) = 0)
      (small : ∀ i ∉ d.zone, v i = 0)
      (half : ∀ i, v i ≠ 0 → p i - p j < 2*l)
      (all : ∀ m : ℤ, 0 < m → Realizes (stretch p j m) χ
        (installed P p A j v) (stars F j d.zone))
      (entry : κ.Known (o+d.nodes) d.zone π p χ l j v (G.trans (liftAt A j v h)))
      (e : ∀ i ∈ d.zone, τ i = stretch p j l i) :
      Locked κ θ π χ Γ slot time cards o (.rise l c) (.rise l d) S τ
        (installed P p A j v) (G.trans (liftAt A j v h))

theorem Locked.layout (a : Locked κ θ π χ Γ slot time cards o c d S₀ τ Q A₀) :
    Gather Γ slot time o c d S₀ := by
  induction a with
  | plain => exact .plain _
  | freeze g e => exact .freeze g e
  | merge _ _ t _ u v => exact .merge u v t
  | rise _ _ _ _ _ _ _ _ _ _ _ _ u => exact .rise _ u

theorem Locked.switch (a : Locked κ θ π χ Γ slot time cards o c d S₀ τ Q A₀)
    (w : ∀ g ∈ S₀, cards g = more g) : Locked κ θ π χ Γ slot time more o c d S₀ τ Q A₀ := by
  induction a with
  | plain z => exact .plain z
  | freeze g e s h =>
    have t := w g (mem_singleton_self _)
    rw [t] at h s ⊢
    exact .freeze g e s h
  | merge _ _ t d u v =>
    exact .merge (u (fun g f => w g (mem_union_left _ f))) (v (fun g f =>
      w g (mem_union_right _ f))) t d
  | rise _ a b c d e f h i j k l z =>
    exact .rise (z w) a b c d e f h i j k l

theorem Locked.sub (a : Locked κ θ π χ Γ slot time cards o c d S₀ τ Q A₀)
    (e : g ∈ S₀) : Lock κ (slot g - (Γ g).nodes) (Γ g) θ π χ (time g) (cards g) := by
  induction a with
  | plain => simp at e
  | freeze g h k =>
    obtain rfl := mem_singleton.mp e
    rw [h,Nat.add_sub_cancel]
    exact k
  | merge _ _ _ _ u v => exact (mem_union.mp e).elim u v
  | rise _ _ _ _ _ _ _ _ _ _ _ _ z => exact z e

theorem Gather.lock [NeZero n] (a : Gather Γ slot time o c d S₀)
    (w : Upper.Kept κ.Known true o d θ π τ χ Q A₀)
    (f : ∀ i, χ i % 2 = 1) : ∃ cards, Locked κ θ π χ Γ slot time cards o c d S₀ τ Q A₀ := by
  induction a generalizing τ Q A₀ with
  | plain => exact ⟨fun _ => ⟨0,π,Q,A₀⟩,.plain (germ w)⟩
  | @freeze o g e =>
    obtain ⟨q,r,t,a,b⟩ := (peak f w).lock
    rw [a,b]
    exact ⟨fun _ => q,.freeze g e r t⟩
  | @merge o c d _ _ I J l h z u v =>
    obtain ⟨P,R,G,H,x,y,m,rfl,rfl⟩ := fork w
    obtain ⟨a,i⟩ := u x
    obtain ⟨b,j⟩ := v y
    refine ⟨fun g => if g ∈ I then a g else b g,.merge (i.switch ?_) (j.switch ?_) z m⟩
    · exact fun g h => (if_pos h).symm
    intro g t
    exact (if_neg (fun k => Finset.disjoint_left.mp z k t)).symm
  | rise _ _ z =>
    obtain ⟨p,j,P,G,A,x,h,u,pos,pin,al,leg,off,cross,sm,half,all,t,e,rfl,rfl⟩ := peak f w
    obtain ⟨q,g⟩ := z u
    exact ⟨q,.rise g pos pin al leg off cross sm half all t e⟩

end NR53.Wedge.Spin.Deferred.Nested
