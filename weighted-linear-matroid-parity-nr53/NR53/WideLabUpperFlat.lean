import NR53.WideLabUpperLabels

/-! A visible cut begins with no stack under its terminal. -/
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

theorem at_cut (pin : j ∈ α.zone) (names : ∀ i ∈ α.zone, ρ i = j)
    (v : ∀ k ∈ α.zone, π k = p k)
    (clean : (tag x n).Fresh o α.zone) (paint : ∀ k ∈ α.zone, s k = tones n x.rows k)
    (base : ∀ k ∈ α.zone, π k = x.table.2 k.val)
    (label : ∀ k, x.root k.val = (root k).val)
    (a : Labels root ρ (.cut l α)) (even : Upper.FitsLeaves (.cut l α) π s)
    (fits : Spin.FitsInside (.stretchBy l α) (LinearEquiv.refl F _) C) :
    ∃ f G, Tops x C root π p o (.stretchBy l α) (LinearEquiv.refl _ _) (leaf F p s j α.zone) f G := by
  apply Branch.single (α:=.stretchBy l α) (j:=j) _ (fun _ h _ u => ⟨h,u⟩)
  obtain ⟨ep,par,other⟩ := even
  have pair := (a j pin).2
  have self := (a j pin).1.trans (names _ pin)
  have small : Phys.binary (rowBits n x.rows) α.zone := by
    intro h
    obtain ⟨i,r,w⟩ := ep
    exact (w (by rw [paint i r]; simp [tones,signs,h i r])).elim
  have z (k) (e : k ∈ α.zone) : x.pile n o k = blankPile F := by
    rw [File.pile,before clean e]
    rfl
  refine ⟨?_,?_,?_,.flat pin (other _ pin) (fun k h => by rw [z _ h]; rfl) (flip_signs pin paint),
    .leaf pin pair (fun k h => by rw [z _ h]; rfl) ?_ ?_,
    .leaf small (fun k h => by rw [z _ h]; rfl)⟩
  · intro k e
    constructor
    · rw [before clean e,File.seed,label k,(pair _).mp e,self]
    rw [File.price,before clean e]
    exact (base k e).symm.trans (v _ e)
  · intro k e
    rw [z _ e]
    have d : TrueDepth (blankPile F) := ⟨Iff.rfl,fun _ h => (Nat.not_lt_zero _ h).elim⟩
    exact ⟨d,by rw [original_base d rfl,v _ e]⟩
  · intro k e
    rw [← v _ pin,← v _ e]
    exact par _ e _ pin
  · intro k e y g
    rw [← fits k y ⟨e,g⟩]
    exact (Spin.confined_id F ∅).off (by simp) _
  · exact fun _ _ => (Spin.confined_id F ∅).axis (by simp)

/-! Cross contacts after restoring a visible parent. -/
theorem upper_at_separate (c : Upper.Build r c₁ ρ π p s P₀ A₀) (d : Upper.Build r c₂ ρ π p s P₁ A₁)
    (h : Disjoint c₁.zone c₂.zone) (e : i ∈ c₁.zone) (b : k ∈ c₂.zone) :
    Spin.physical (form (A₀.trans A₁)) i k = 0 := by
  have u : A₀ (basisElt F i) = gen F (mat A₀ (axis F i)) := c.axis _
  have v : A₁ (basisElt F k) = gen F (mat A₁ (axis F k)) := d.axis _
  change vac ((A₀.trans A₁) (basisElt F i * basisElt F k)) / _ = _
  rw [c.confined.across d.confined h e b u,u,v,map_mul,vac_gen,zero_mul,zero_div]

theorem upper_zero_off (c : Upper.Build r c₁ ρ π p s P₀ A₀) (e : i ∈ c₁.zone)
    (b : k ∈ c₁.zone) (u : ¬c₁.full.together i k) : Spin.physical (form A₀) i k = 0 := by
  induction c with
  | real w => exact zero_off w e b u
  | cut | raise => exact (u ⟨e,b⟩).elim
  | adjust _ _ _ t => exact t e b u
  | @merge c₁ c₂ _ _ _ _ _ _ A₀ A₁ c d h a z =>
    have sw : A₀.trans A₁ = A₁.trans A₀ :=
      LinearEquiv.ext (c.confined.commute h d.confined.inside d.confined.remote)
    rcases (show i ∈ c₁.zone ∪ c₂.zone from e) with v|v <;>
      rcases (show k ∈ c₁.zone ∪ c₂.zone from b) with w|w
    · rw [at_left c.confined d.confined h v w]
      exact a v w (fun y => u (.inl y))
    · exact upper_at_separate c d h v w
    · rw [sw]
      exact upper_at_separate d c h.symm v w
    rw [sw,at_left d.confined c.confined h.symm v w]
    exact z v w (fun y => u (.inr y))

theorem upper_cross_read (c : Upper.Build r c₁ ρ π p s P₀ A₀) (e : i ∈ c₁.zone)
    (b : k ∈ c₁.zone) (u : ¬c₁.full.together i k) (A : Form F (Fin n → F)) :
    Spin.physical (forestForm A A₀) i k =
      mat A₀ (axis F i) ⬝ᵥ Spin.physical A *ᵥ mat A₀ (axis F k) := by
  rw [forest_step A c.operator c.confined.one]
  change Spin.physical (form A₀) i k + A.val (mat A₀ (axis F i)) (mat A₀ (axis F k)) = _
  rw [upper_zero_off c e b u,zero_add]
  exact congrArg (fun X : Form F (Fin n → F) =>
    X.val (mat A₀ (axis F i)) (mat A₀ (axis F k))) (matrix_read A).symm

theorem upper_at_raise {h : v j = 1} (c : Upper.Build r c₁ ρ π p s P₀ A₀)
    (a : FitsInside (.stretchBy l c₁.full) (A₀.trans (liftAt A j v h)) C)
    (e : i ∈ c₁.zone) (b : k ∈ c₁.zone) (u : ¬c₁.full.together i k) :
    C i k = mat A₀ (axis F i) ⬝ᵥ Spin.physical A *ᵥ mat A₀ (axis F k) := by
  rw [← a i k ⟨e,b⟩,← upper_cross_read c e b u A,
    unit_form c.operator c.confined.one
      (by simp only [liftAt,assembled,LinearEquiv.trans_apply,change_apply,pairing_apply,A.one,map_one]),
    form_lift,forest_step A c.operator c.confined.one]

/-! Refill on disjoint mixtures of cut and ordinary components. -/
set_option maxHeartbeats 500000 in
theorem Tops.mixed (u : Tops x C root π p o c₁.full A₀ P₀ f G)
    (v : Tops x C root π p m c₂.full A₁ P₁ g T) (d : Disjoint c₁.full.zone c₂.full.zone)
    (l : Upper.Build r c₁ ρ π p s P₀ A₀) (t : Upper.Build r c₂ ρ π p s P₁ A₁)
    (w : (tag x n).Span o m c₂.full.zone) (a : o ≤ m) :
    ∃ f G, Tops x C root π p m (.merge c₁.full c₂.full) (A₀.trans A₁) (Spin.combine P₀ P₁) f G := by
  let R := paste c₁.full.zone G T
  have c : Central R := by
    intro i w b x y e
    unfold R paste at e
    split at e
    · exact u.central e
    · exact v.central e
  have split := u.split.join v.split d
  refine ⟨_,R,split,c,?_,?_⟩
  · rw [Spin.Structure.zone,centers_paste d]
    have y : Disjoint (centers f c₁.full.zone) (centers g c₂.full.zone) :=
      d.mono (fun _ b => b.1) (fun _ b => b.1)
    have b := splice R y c
    have e : Join R (centers f c₁.full.zone) = Join G (centers f c₁.full.zone) :=
      replaceJoin (fun _ z => paste_left z.1)
    have e' : Join R (centers g c₂.full.zone) = Join T (centers g c₂.full.zone) :=
      replaceJoin (fun _ z => paste_right d z.1)
    rw [e,e'] at b
    exact fun _ _ => (u.raw.combine v.raw _ _).trans (b _ _)
  rw [Spin.Structure.zone,centers_paste d]
  rintro k (b|b)
  · have stay : ∀ i k, (Spin.Structure.merge c₁.full c₂.full).together i k → k ∈ c₁.full.zone → i ∈ c₁.full.zone := by
      rintro i k (z|z) y
      · exact (Spin.Structure.member z).1
      exact (Set.disjoint_left.mp d y (Spin.Structure.member z).2).elim
    rw [u.split.part_eq split Set.subset_union_left stay (fun _ z => paste_left z) b,
      show R k = G k from paste_left b.1]
    apply (u.part _ b).change (fun _ _ => rfl) (fun _ _ => rfl)
    · exact fun _ z => (after w a (Set.disjoint_left.mp d (u.split.closed b z))).symm
    exact fun _ z => (l.confined.rest d t.confined (u.split.closed b z)).symm
  have stay : ∀ i k, (Spin.Structure.merge c₁.full c₂.full).together i k → k ∈ c₂.full.zone → i ∈ c₂.full.zone := by
    rintro i k (z|z) y
    · exact (Set.disjoint_left.mp d.symm y (Spin.Structure.member z).2).elim
    exact (Spin.Structure.member z).1
  rw [v.split.part_eq split Set.subset_union_right stay (fun _ z => paste_right d z) b,
    show R k = T k from paste_right d b.1]
  apply (v.part _ b).change (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  intro i z
  rw [Spin.unit_mat l.operator l.confined.one,LinearMap.comp_apply,
    l.confined.axis (Set.disjoint_left.mp d.symm (v.split.closed b z))]

/-! Pushing one node above a contracted cut. -/
theorem upper_short_node (b : Upper.Build r c₁ ρ π p s P₀ A₀)
    (even : c₁.FitsLeaves π s)
    (c : ∀ i ∈ c₁.full.zone, s i = tones n d i) (u : j ∈ c₁.full.zone)
    (z : Realizes (stretch p j l) s (Spin.installed P₀ p A j v) (stars F j c₁.full.zone)) :
    Phys.binary (rowBits n d) c₁.full.zone := by
  intro w
  have q (i) (e : i ∈ c₁.full.zone) : s i = -1 := by
    rw [c _ e]
    simp [tones,signs,w i e]
  obtain ⟨k,m,f⟩ := b.other even u
  exact ⟨k,j,fun _ e => Spin.only_pair ((b.ordinary even q).column_node q u z) m u f e⟩

theorem upper_even_node {h : v j = 1} (b : Upper.Build r (.rise l c₁) ρ π (stretch p j l) s
    (Spin.installed P₀ p A j v) (A₀.trans (Spin.liftAt A j v h)))
    (c : c₁.FitsLeaves π s) (m : i ∈ c₁.full.zone)
    (z : Realizes (stretch p j l) s (Spin.installed P₀ p A j v) (stars F j c₁.full.zone)) :
    stretch p j l i % 2 = stretch p j l j % 2 := by
  have a := Spin.EvenCost.same (b.parity c) z m
  simp only [stretch,↓reduceIte]
  split <;> omega

set_option maxHeartbeats 600000 in
theorem Tops.upper {h : v j = 1} (t : Tops x C root π p o c₁.full A₀ P₀ f G)
    (child : Upper.Build r c₁ ρ π p s P₀ A₀)
    (pos : 0 < l) (held : j ∈ c₁.full.zone) (allow : Allowed p s j v)
    (legal : Wedge.Legal p s A) (off : ∀ i ∉ c₁.full.zone, A.val (axis F i) = 0)
    (cross : ∀ i k, c₁.full.together i k → A.val (axis F i) (axis F k) = 0)
    (small : ∀ i ∉ c₁.full.zone, v i = 0)
    (range : r = true → ∀ i, v i ≠ 0 → p i - p j < 2*l)
    (all : ∀ m : ℤ, 0 < m → Realizes (stretch p j m) s (installed P₀ p A j v) (stars F j c₁.full.zone))
    (entry : (tag x n).Known o c₁.full.zone π p s l j v (A₀.trans (liftAt A j v h)))
    (data : StoredAt n x.rows x.blocks o c₁.full.zone A)
    (c : ∀ i ∈ c₁.full.zone, s i = tones n x.rows i) (even : c₁.FitsLeaves π s)
    (fits : FitsInside (.stretchBy l c₁.full) (A₀.trans (liftAt A j v h)) C) :
    ∃ f G, Tops x C root π (stretch p j l) (o+1) (.stretchBy l c₁.full) (A₀.trans (liftAt A j v h))
      (installed P₀ p A j v) f G := by
  apply Branch.single (j:=j) (α:=.stretchBy l c₁.full) _ (fun _ y _ z => ⟨y,z⟩)
  have b := Upper.Build.raise (h:=h) child pos held allow legal off small range all
  have r := correct_side legal off c
  have w := t.points entry data r
  have y := t.inside held h allow c r cross
  have len (i) (e : i ∈ c₁.full.zone) : (x.pile n (o+1) i).1 = l.toNat := by
    rw [filled entry e (t.live e).head]
    rfl
  refine ⟨fun _ a => raised entry a (t.live a).price,t.nextPast entry pos,
    fun _ a => upper_even_node b even a (all _ pos),?_,?_,
    t.nextThin _ rfl rfl w (upper_short_node child even c held (all _ pos))⟩
  · refine .high held (child.other even held) (by omega) len ?_ w y
      (fun k a => (t.part k a).shelf) b.good.located ?_
    · intro i _
      rw [Int.toNat_of_nonneg pos.le]
      rfl
    intro u e
    exact with_tones c b.good.located (all u (by omega))
  · refine .node (v:=fun i => mat A₀ (axis F i)) held y.child y.subset w
      (fun k a => (t.part k a).tree) ?_ ?_
    · intro i z k a n
      exact upper_at_raise child fits z a (fun h => n ((t.split.same i z k a).mpr h))
    intro i _
    rw [unit_mat child.operator child.confined.one,LinearMap.comp_apply,lift_mat,layer_lift]
    rfl

end NR53.Branched.Refill
