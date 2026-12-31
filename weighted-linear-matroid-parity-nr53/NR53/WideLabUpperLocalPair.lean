import NR53.WideLabUpperFlat

/-! The binary label condition is needed only inside the real parts. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Refill
open Matrix Finset Skew Wedge Front Phys
variable {F : Type} [Field F] [DecidableEq F] {n d o m a b : ℕ}
variable {x : File F} {r : Bool} {i j k : Fin n} {L J : Set (Fin n)}
  {p s π q t u : Fin n → ℤ} {l : ℤ} {v : Fin n → F}
  {root f g : Fin n → Fin n} {r₀ : Mem ℕ} {h h' : Fin n → Pile F}
  {C : Matrix (Fin n) (Fin n) F} {A H : Form F (Fin n → F)}
  {P₀ P₁ Q₀ Q₁ : FamilyOut F (Fin n)}
  {A₀ A₁ B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α β : Spin.Structure (Fin n)}
local notation "V" => Fin n → F
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
variable {G T R : Fin n → FamilyOut F (Fin n)}
open Reader
open Spin
open NR53.Wedge.Spin.Deferred
variable {ρ : Fin n → Fin n} {c c₁ c₂ : Upper (Fin n)}

theorem local_pair (ne : i ≠ j) (v : ∀ k ∈ ({j,i} : Set (Fin n)), π k = p k)
    (clean : (tag x n).Fresh o {j,i}) (paint : ∀ k ∈ ({j,i} : Set (Fin n)), s k = tones n x.rows k)
    (base : ∀ k ∈ ({j,i} : Set (Fin n)), π k = x.table.2 k.val)
    (label : ∀ k, x.root k.val = (root k).val)
    (a : localName root j i) (even : (π i + π j) % 2 = 0)
    (fits : Spin.FitsInside (.pair j i) (LinearEquiv.refl F _) C) :
    ∃ f G, Tops x C root π p o (.pair j i) (LinearEquiv.refl _ _) (leaf F p s j {j,i}) f G := by
  apply Branch.single (α:=.pair j i) (j:=j) _ (fun _ h _ u => ⟨h,u⟩)
  have first : j ∈ ({j,i} : Set (Fin n)) := .inl rfl
  have next : i ∈ ({j,i} : Set (Fin n)) := .inr rfl
  have pair (k) : k ∈ ({j,i} : Set (Fin n)) ↔ root k = root j := by
    constructor
    · rintro (rfl|rfl)
      · rfl
      exact a.2.1.trans a.1.symm
    intro w
    exact a.2.2 k (w.trans a.1)
  have z (k) (e : k ∈ ({j,i} : Set (Fin n))) : x.pile n o k = blankPile F := by
    rw [File.pile,before clean e]
    rfl
  refine ⟨?_,?_,?_,.flat first ⟨i,next,ne⟩ (fun k h => by rw [z _ h]; rfl) (flip_signs first paint),
    .leaf first pair (fun k h => by rw [z _ h]; rfl) ?_ ?_,
    .leaf (fun _ => ⟨j,i,fun _ h => h⟩) (fun k h => by rw [z _ h]; rfl)⟩
  · intro k e
    constructor
    · rw [before clean e,File.seed,label k,(pair _).mp e,a.1]
    rw [File.price,before clean e]
    exact (base k e).symm.trans (v _ e)
  · intro k e
    rw [z _ e]
    have d : TrueDepth (blankPile F) := ⟨Iff.rfl,fun _ h => (Nat.not_lt_zero _ h).elim⟩
    exact ⟨d,by rw [original_base d rfl,v _ e]⟩
  · intro k e
    rcases (show k = j ∨ k = i from e) with rfl|rfl
    · rfl
    rw [← v _ first,← v _ next]
    omega
  · intro k e y g
    rw [← fits k y ⟨e,g⟩]
    exact (Spin.confined_id F ∅).off (by simp) _
  · exact fun _ _ => (Spin.confined_id F ∅).axis (by simp)

theorem local_placed (q : Orders x r o α π p s P₀ A₀)
    (label : ∀ k, x.root k.val = (root k).val)
    (a : α.Pairs (localName root))
    (even : α.EvenFees π) (base : ∀ i ∈ α.zone, π i = x.table.2 i.val)
    (paint : ∀ i ∈ α.zone, s i = tones n x.rows i)
    (clean : (tag x n).Fresh o α.zone) (fits : FitsInside α A₀ C) :
    ∃ f G, Tops x C root π p (o+α.nodes) α A₀ P₀ f G := by
  induction q with
  | void => exact empty _ _ _ _ _ _
  | pair d v _ => exact local_pair d v clean paint base label a even fits
  | merge c d w h k =>
    have g := c.kept.taped.built
    have u := d.kept.taped.built
    obtain ⟨l,t⟩ := fits.join g.confined u.confined w
    obtain ⟨f,G,v⟩ := h a.1 even.1 (fun _ y => base _ (.inl y)) (fun _ y => paint _ (.inl y))
      (clean.sub Set.subset_union_left) l
    obtain ⟨b,H,z⟩ := k a.2 even.2 (fun _ y => base _ (.inr y)) (fun _ y => paint _ (.inr y))
      (clean.next w c.kept.taped.span) t
    rw [Structure.nodes,← Nat.add_assoc]
    exact v.merge z w g u d.kept.taped.span (Nat.le_add_right _ _)
  | raise c pos held allow legal off cross small range all entry data ih =>
    have d := c.kept.taped.built
    obtain ⟨f,G,v⟩ := ih a even base paint clean (fits.down d cross)
    rw [Structure.nodes,← Nat.add_assoc]
    exact v.push d pos held allow legal off cross small range all entry data paint even fits
  | adjust _ _ y v =>
    obtain ⟨f,G,k⟩ := v a (even.congr (fun _ q => (y _ q).1.symm))
      (fun _ q => (y _ q).1.trans (base _ q)) (fun _ q => (y _ q).2.2.trans (paint _ q))
      clean fits
    exact ⟨_,_,k.change y⟩

/-! The postorder file builds the complete contracted shelf and its physical tree. -/
theorem upper_placed (q : Upper.Routed (tag x n) (StoredAt n x.rows x.blocks) r o c ρ π p s P₀ A₀)
    (label : ∀ k, x.root k.val = (root k).val)
    (a : Labels root ρ c)
    (even : c.FitsLeaves π s) (base : ∀ i ∈ c.full.zone, π i = x.table.2 i.val)
    (paint : ∀ i ∈ c.full.zone, s i = tones n x.rows i)
    (clean : (tag x n).Fresh o c.full.zone) (fits : FitsInside c.full A₀ C) :
    ∃ f G, Tops x C root π p (o+c.nodes) c.full A₀ P₀ f G := by
  induction q with
  | real h => exact local_placed h label a even base paint clean fits
  | cut pos pin names v _ => exact at_cut pin names v clean paint base label a even fits
  | merge c d w h k =>
    have g := c.kept.taped.built
    have u := d.kept.taped.built
    obtain ⟨l,t⟩ := fits.join g.confined u.confined w
    obtain ⟨f,G,v⟩ := h a.1 even.1 (fun _ y => base _ (.inl y)) (fun _ y => paint _ (.inl y))
      (clean.sub Set.subset_union_left) l
    obtain ⟨b,H,z⟩ := k a.2 even.2 (fun _ y => base _ (.inr y)) (fun _ y => paint _ (.inr y))
      (clean.next w c.kept.taped.span) t
    rw [Upper.nodes,← Nat.add_assoc]
    exact v.mixed z w g u d.kept.taped.span (Nat.le_add_right _ _)
  | raise c pos held allow legal off cross small range all entry data ih =>
    have d := c.kept.taped.built
    obtain ⟨f,G,v⟩ := ih a even base paint clean (d.down fits cross)
    rw [Upper.nodes,← Nat.add_assoc]
    exact v.upper d pos held allow legal off cross small range all entry data paint even fits
  | adjust _ _ y v =>
    obtain ⟨f,G,k⟩ := v (a.congr (fun _ q => (y _ q).2.2.2.symm)) (even.congr (fun _ q => ⟨(y _ q).1.symm,(y _ q).2.2.1.symm⟩))
      (fun _ q => (y _ q).1.trans (base _ q)) (fun _ q => (y _ q).2.2.1.trans (paint _ q))
      clean fits
    exact ⟨_,_,k.change (fun i t => ⟨(y i t).1,(y i t).2.1,(y i t).2.2.1⟩)⟩

theorem upper_complete (q : Upper.Routed (tag x n) (StoredAt n x.rows x.blocks) r 0 c ρ π p s P₀ A₀)
    (label : ∀ k, x.root k.val = (root k).val)
    (a : Labels root ρ c)
    (even : c.FitsLeaves π s) (base : ∀ i ∈ c.full.zone, π i = x.table.2 i.val)
    (paint : ∀ i ∈ c.full.zone, s i = tones n x.rows i)
    (num : x.count = c.nodes) (blank : Blank c.full H) :
    ∃ f G, Tops x (Spin.physical (forestForm H A₀)) root π p x.count c.full A₀ P₀ f G := by
  rw [num,← Nat.zero_add c.nodes]
  exact upper_placed q label a even base paint (by intro i h; omega)
    (q.kept.taped.built.surface blank)

end NR53.Branched.Refill
