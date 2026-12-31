import NR53.RefillUntil
import NR53.ThinPile

/-! Representatives form a retraction of the active coordinates. Its fibers agree with the outer parts of the combinatorial forest. -/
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

section
open scoped Classical

structure Division (α : Spin.Structure (Fin n)) (f : Fin n → Fin n) : Prop where
  inside : ∀ i ∈ α.zone, f i ∈ centers f α.zone
  outside : ∀ i ∉ α.zone, f i = i
  same : ∀ i ∈ α.zone, ∀ k ∈ α.zone, f i = f k ↔ α.together i k

theorem Division.closed (d : Division α f) (v : j ∈ centers f α.zone) :
    part f j ⊆ α.zone := by
  intro i e
  by_contra a
  exact a (((d.outside i a).symm.trans (show f i = j from e)).symm ▸ v.1)

def paste {Y : Type} (L : Set (Fin n)) (f g : Fin n → Y) :=
  fun i => if i ∈ L then f i else g i

theorem paste_left {Y : Type} {f g : Fin n → Y} (w : i ∈ L) :
    paste L f g i = f i := ite_eq_left w

theorem paste_right {Y : Type} {f g : Fin n → Y} (d : Disjoint L J) (w : i ∈ J) :
    paste L f g i = g i := ite_eq_right (Set.disjoint_left.mp d.symm w)

theorem Division.join (e : Division α f) (h : Division β g) (d : Disjoint α.zone β.zone) :
    Division (.merge α β) (paste α.zone f g) := by
  refine ⟨?_,?_,?_⟩
  · intro i z
    rcases (show i ∈ α.zone ∪ β.zone from z) with a|b
    · rw [paste_left a]
      have v := e.inside i a
      exact ⟨.inl v.1,(paste_left v.1).trans v.2⟩
    rw [paste_right d b]
    have v := h.inside i b
    exact ⟨.inr v.1,(paste_right d v.1).trans v.2⟩
  · intro i z
    exact (ite_eq_right (show i ∉ α.zone from fun w => z (.inl w))).trans
      (h.outside i (fun w => z (.inr w)))
  · intro i x k y
    constructor
    · intro v
      rcases (show i ∈ α.zone ∪ β.zone from x) with a|b <;>
        rcases (show k ∈ α.zone ∪ β.zone from y) with c|r
      · rw [paste_left a,paste_left c] at v
        exact .inl ((e.same _ a _ c).mp v)
      · rw [paste_left a,paste_right d r] at v
        exact (Set.disjoint_left.mp d (e.inside _ a).1 (v.symm ▸ (h.inside _ r).1)).elim
      · rw [paste_right d b,paste_left c] at v
        exact (Set.disjoint_left.mp d (e.inside _ c).1 (v ▸ (h.inside _ b).1)).elim
      rw [paste_right d b,paste_right d r] at v
      exact .inr ((h.same _ b _ r).mp v)
    · rintro (u|v)
      · obtain ⟨a,b⟩ := Spin.Structure.member u
        rw [paste_left a,paste_left b]
        exact (e.same _ a _ b).mpr u
      obtain ⟨a,b⟩ := Spin.Structure.member v
      rw [paste_right d a,paste_right d b]
      exact (h.same _ a _ b).mpr v

theorem centers_paste (d : Disjoint L J) :
    centers (paste L f g) (L ∪ J) = centers f L ∪ centers g J := by
  ext i
  constructor
  · rintro ⟨a|b,w⟩
    · exact .inl ⟨a,(paste_left a).symm.trans w⟩
    exact .inr ⟨b,(paste_right d b).symm.trans w⟩
  · rintro (⟨a,w⟩|⟨b,w⟩)
    · exact ⟨.inl a,(paste_left a).trans w⟩
    exact ⟨.inr b,(paste_right d b).trans w⟩

theorem Division.part_eq (c : Division α f) (t : Division β g)
    (sub : α.zone ⊆ β.zone) (stay : ∀ a b, β.together a b → b ∈ α.zone → a ∈ α.zone) (eq : ∀ i ∈ α.zone, g i = f i)
    (q : j ∈ centers f α.zone) : part g j = part f j := by
  ext i
  constructor
  · intro h
    have z := t.closed ⟨sub q.1,(eq _ q.1).trans q.2⟩ h
    change g i = j at h
    have a : g i = g j := h.trans ((eq _ q.1).trans q.2).symm
    have x := (t.same _ z _ (sub q.1)).mp a
    change f i = j
    exact (eq _ (stay i j x q.1)).symm.trans h
  · intro h
    exact (eq _ (c.closed q h)).trans h

end

/-! An unordered product over disjoint sets of representatives agrees with the two successive products on all raw outputs. -/
theorem splice (G : Fin n → FamilyOut F (Fin n)) (d : Disjoint L J) (c : Central G) :
    Spin.Parallel (Spin.combine (Join G L) (Join G J)) (Join G (L ∪ J)) := by
  intro w x
  constructor
  · rintro ⟨_,_,_,_,_,_,_,_,_,_,v,u,rfl,_,rfl,_⟩
    exact ⟨_,_,v.attach u d⟩
  rintro ⟨b,y,h⟩
  obtain ⟨_,_,_,_,_,_,_,_,v,u,rfl,rfl⟩ := h.split L c
  rw [show (L ∪ J) ∩ L = L by grind] at v
  exact ⟨_,_,_,_,_,_,_,_,_,_,v,u.weaken (by grind),rfl,rfl,rfl,rfl⟩

theorem replaceJoin (c : ∀ i ∈ L, G i = T i) : Join G L = Join T L :=
  Join.names (f:=id) (g:=id) (fun _ e => ⟨e,rfl,c _ e⟩) (fun _ e => ⟨e,rfl⟩)

theorem blankJoin (G : Fin n → FamilyOut F (Fin n)) :
    Spin.Parallel (Spin.neutral F (Fin n)) (Join G ∅) := by
  intro w x
  constructor
  · rintro ⟨_,_,rfl,_,rfl,_⟩
    exact ⟨_,_,.empty _⟩
  · rintro ⟨_,_,g⟩
    cases g with
    | empty => exact ⟨0,1,rfl,rfl,rfl,rfl⟩
    | take m => exact False.elim m

theorem loneJoin (e : P₀ 0 0 1 1) (j : Fin n) :
    Spin.Parallel P₀ (Join (fun _ => P₀) {j}) := by
  intro w x
  constructor
  · rintro ⟨b,y,t⟩
    have z : Join (fun _ : Fin n => P₀) {j} (w+0) (b+0) (x*1) (y*1) :=
      .take (Set.mem_singleton _) t (.empty _)
    simp only [add_zero,mul_one] at z
    exact ⟨_,_,z⟩
  · rintro ⟨_,_,g⟩
    cases g with
    | empty => exact ⟨_,_,e⟩
    | @take _ a _ _ _ _ _ _ _ _ m q b =>
      have t : a = j := m
      subst a
      rw [Set.sdiff_self] at b
      cases b with
      | empty => simp only [add_zero,mul_one]; exact ⟨_,_,q⟩
      | take f => exact False.elim f

/-! Invariant at the end of one portion of the postorder scan. All prices, addresses and histories here are the projections of a single cell. -/
structure Branch (x : File F) (C : Matrix (Fin n) (Fin n) F) (root : Fin n → Fin n)
    (π p : Fin n → ℤ) (o : ℕ) (B : Op) (j : Fin n) (L : Set (Fin n))
    (P₀ : FamilyOut F (Fin n)) : Prop where
  live : ∀ i ∈ L, Live x n o i j (p i)
  past : Past (x.pile n o) π p j L
  tint : ∀ i ∈ L, p i % 2 = p j % 2
  shelf : Shelf (tones n x.rows) p (x.pile n o) j L P₀
  tree : Tree C root (x.pile n o) j L (fun i => Spin.mat B (axis F i))
  thin : ThinPile (rowBits n x.rows) (x.pile n o) L

structure Tops (x : File F) (C : Matrix (Fin n) (Fin n) F) (root : Fin n → Fin n)
    (π p : Fin n → ℤ) (o : ℕ) (α : Spin.Structure (Fin n)) (B : Op)
    (P₀ : FamilyOut F (Fin n)) (f : Fin n → Fin n) (G : Fin n → FamilyOut F (Fin n)) : Prop where
  split : Division α f
  central : Central G
  raw : Spin.Parallel P₀ (Join G (centers f α.zone))
  part : ∀ k ∈ centers f α.zone, Branch x C root π p o B k (Reader.part f k) (G k)

theorem Branch.change (e : Branch x C root π p o B j L P₀)
    (a : ∀ i ∈ L, π i = t i) (b : ∀ i ∈ L, p i = q i)
    (h : ∀ i ∈ L, x.cell i.val o = x.cell i.val m)
    (d : ∀ i ∈ L, Spin.mat B (axis F i) = Spin.mat A₀ (axis F i)) :
    Branch x C root t q m A₀ j L P₀ := by
  have y (i) (v : i ∈ L) : x.pile n o i = x.pile n m i :=
    congrArg (fun r => r.2.2) (h _ v)
  have z (i) (v : i ∈ L) : Pile.Same (x.pile n o i) (x.pile n m i) := by
    rw [y _ v]
    exact .refl _
  refine ⟨?_,?_,?_,e.shelf.move b z,e.tree.change (fun _ v => .inr (z _ v)) d,
    e.thin.change (fun _ v => .inr (z _ v))⟩
  · intro i v
    obtain ⟨l,r⟩ := e.live i v
    unfold File.price at r
    constructor
    · rw [← h _ v,l]
    · rw [File.price,← h _ v,r,b _ v]
  · intro i v
    rw [← y i v,← a _ v,← b _ v]
    exact e.past _ v
  · intro i v
    rw [← b _ v,← b j e.shelf.held,e.tint _ v]

theorem Tops.change (e : Tops x C root π p o α B P₀ f G)
    (a : ∀ i ∈ α.zone, π i = t i ∧ p i = q i ∧ s i = u i) :
    Tops x C root t q o α B P₀ f G := by
  refine ⟨e.split,e.central,e.raw,?_⟩
  intro k r
  exact (e.part _ r).change (fun i b => (a i (e.split.closed r b)).1)
    (fun i b => (a i (e.split.closed r b)).2.1) (fun _ _ => rfl) (fun _ _ => rfl)

theorem Tops.live (e : Tops x C root π p o α B P₀ f G) (h : i ∈ α.zone) :
    Live x n o i (f i) (p i) := (e.part _ (e.split.inside _ h)).live _ rfl

theorem Tops.past (e : Tops x C root π p o α B P₀ f G) (h : i ∈ α.zone) :
    TrueDepth (x.pile n o i) ∧ π i = originalPrice i (f i) (p i) (x.pile n o i) :=
  (e.part _ (e.split.inside _ h)).past _ rfl

theorem odd (n d : ℕ) (i : Fin n) : tones n d i % 2 = 1 := by
  unfold tones signs
  split <;> decide

/-! Between distinct parts the encoded initial form vanishes. The entire cross entry of the combined form therefore comes from the newly stored matrix. -/
section
open Spin

theorem at_left (c : Confined A₀ L) (d : Confined A₁ J) (h : Disjoint L J)
    (e : i ∈ L) (b : k ∈ L) :
    Spin.physical (form (A₀.trans A₁)) i k = Spin.physical (form A₀) i k := by
  have y := (c.pair i k e b).more (show L ⊆ Jᶜ from fun _ u => Set.disjoint_left.mp h u)
  change vac (A₁ (A₀ (basisElt F i * basisElt F k))) / vac (A₁ (A₀ 1)) =
    vac (A₀ (basisElt F i * basisElt F k)) / vac (A₀ 1)
  rw [d.fixed y,c.one,d.one]

theorem at_separate (c : Built r α π p s P₀ A₀) (d : Built r β π p s P₁ A₁)
    (h : Disjoint α.zone β.zone) (e : i ∈ α.zone) (b : k ∈ β.zone) :
    Spin.physical (form (A₀.trans A₁)) i k = 0 := by
  have u : A₀ (basisElt F i) = gen F (mat A₀ (axis F i)) := c.axis _
  have v : A₁ (basisElt F k) = gen F (mat A₁ (axis F k)) := d.axis _
  change vac ((A₀.trans A₁) (basisElt F i * basisElt F k)) / _ = _
  rw [c.confined.across d.confined h e b u,u,v,map_mul,vac_gen,zero_mul,zero_div]

theorem zero_off (c : Built r α π p s P₀ A₀) (e : i ∈ α.zone)
    (b : k ∈ α.zone) (u : ¬α.together i k) : Spin.physical (form A₀) i k = 0 := by
  induction c with
  | void => exact e.elim
  | pair | raise => exact (u ⟨e,b⟩).elim
  | adjust _ _ _ t => exact t e b u
  | @merge α β _ _ _ _ _ A₀ A₁ c d h a z =>
    have sw : A₀.trans A₁ = A₁.trans A₀ :=
      LinearEquiv.ext (c.confined.commute h d.confined.inside d.confined.remote)
    rcases (show i ∈ α.zone ∪ β.zone from e) with v|v <;>
      rcases (show k ∈ α.zone ∪ β.zone from b) with w|w
    · rw [at_left c.confined d.confined h v w]
      exact a v w (fun y => u (.inl y))
    · exact at_separate c d h v w
    · rw [sw]
      exact at_separate d c h.symm v w
    rw [sw,at_left d.confined c.confined h.symm v w]
    exact z v w (fun y => u (.inr y))

theorem matrix_read (A : Form F (Fin n → F)) :
    matrixForm (A.table_alt (axis F)) = A := by
  apply form_ext
  intro i j
  rw [matrix_at]
  rfl

theorem cross_read (c : Built r α π p s P₀ A₀) (e : i ∈ α.zone)
    (b : k ∈ α.zone) (u : ¬α.together i k) (A : Form F (Fin n → F)) :
    Spin.physical (forestForm A A₀) i k =
      mat A₀ (axis F i) ⬝ᵥ Spin.physical A *ᵥ mat A₀ (axis F k) := by
  rw [forest_step A c.operator c.confined.one]
  change Spin.physical (form A₀) i k + A.val (mat A₀ (axis F i)) (mat A₀ (axis F k)) = _
  rw [zero_off c e b u,zero_add]
  exact congrArg (fun X : Form F (Fin n → F) =>
    X.val (mat A₀ (axis F i)) (mat A₀ (axis F k))) (matrix_read A).symm

theorem at_raise {h : v j = 1} (c : Built r α π p s P₀ A₀)
    (a : FitsInside (.stretchBy l α) (A₀.trans (liftAt A j v h)) C)
    (e : i ∈ α.zone) (b : k ∈ α.zone) (u : ¬α.together i k) :
    C i k = mat A₀ (axis F i) ⬝ᵥ Spin.physical A *ᵥ mat A₀ (axis F k) := by
  rw [← a i k ⟨e,b⟩,← cross_read c e b u A,
    unit_form c.operator c.confined.one
      (by simp only [liftAt,assembled,LinearEquiv.trans_apply,change_apply,pairing_apply,A.one,map_one]),
    form_lift,forest_step A c.operator c.confined.one]

end

end NR53.Branched.Refill
