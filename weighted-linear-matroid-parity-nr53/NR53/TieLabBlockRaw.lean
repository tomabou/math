import NR53.TieLabBlockExtend
import NR53.TieLabGaugeEnd

/-! Translation of the local pair placement fixes every omitted coordinate. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Forest
open Matrix Finset Skew Wedge Phys Front Classical Branched
open Wedge.Spin Phys.Reader Wedge.Spin.Crop
open scoped symmDiff
variable {F Y : Type} [Field F] [DecidableEq F] {n r p h : ℕ}
  {A : Mat F r p} {S T : Selection r} {L : Prices r h}
  {U V : Selection p} {w : Fin p → ℤ} {a : Layout p S n}
  {τ : Reprice.Task (Ordinary.Name p S) n}
  {i j k : Fin n} {K J C B D G H₀ : Matrix (Fin n) (Fin n) F}
  {π P Q σ : Fin n → ℤ} {g : Fin n → Y} {W : Set (Fin n)}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}
  {α β γ : Spin.Structure (Fin n)} {r₀ : Bool} {κ : Replace.Packet F}
  {O R : Form F (Fin n → F)} {P₀ : FamilyOut F (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
open Retie
variable [NeZero n]
variable {X Y₀ Z₀ : Set (Fin n)} {G' K' D' C' : Matrix (Fin n) (Fin n) F}
  {E₀ E₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α' β' : Spin.Structure (Fin n)}
variable {m : ℕ} [NeZero m] {e : Fin m ↪ Fin n}
  {k₀ j₀ : Fin m} {D₀ K₀ G₀ : Matrix (Fin m) (Fin m) F}
  {Q₀ R₀ : Form F (Fin m → F)}
  {T₀ T₁ : Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)}
  {η ζ : Spin.Structure (Fin m)}
variable {V₀ : Selection p} {τ₀ : Reprice.Task (↥V₀) m}
  {π₀ P₁ Q₁ σ₀ : Fin m → ℤ} {n₀ : ℕ} {κ₀ : Replace.Packet F}
  {Y₁ : FamilyOut F (Fin m)} {x₀ : Refill.File F}

def Placed (a : Layout p S n) (τ : Reprice.Task (↥V₀) m) (e : Fin m ↪ Fin n) :=
  ∀ i b, e (τ.place (i,b)) = a.leg (i.val,b)

theorem Placed.gauge (u : Placed a τ₀ e) (v : Gauge.PairMap τ₀ G₀) :
    BasisMove a (inflate e G₀) := by
  refine ⟨(inflate_block _ _).invertible (by rw [inflate_slice];exact v.unit),?_⟩
  intro i j h
  rcases (inflate_block e G₀).side h with d|⟨⟨i,rfl⟩,⟨j,rfl⟩⟩
  · exact Or.inl d
  rw [inflate_at] at h
  have b := (Gauge.names τ₀ i j).mp (v.local_pair _ _ h)
  let k := τ₀.name j
  have y (t : Fin m) (w : τ₀.name t = k) :
      ∃ b, e t = a.leg (k.val,b) := by
    rw [← w]
    rcases τ₀.pairs t rfl with q|q
    · exact ⟨false,(congrArg e q).trans (u _ _)⟩
    exact ⟨true,(congrArg e q).trans (u _ _)⟩
  obtain ⟨w,l⟩ := y i b
  obtain ⟨d,g⟩ := y j rfl
  exact Or.inr ⟨_,_,_,l,g⟩

theorem Placed.same (u : Placed a τ₀ e) (i : Fin m) :
    ∃ k b, e i = a.leg (k,b) ∧ k ∈ V₀ := by
  rcases τ₀.pairs i rfl with v|v
  · exact ⟨_,false,(congrArg e v).trans (u _ _),Subtype.property _⟩
  exact ⟨_,true,(congrArg e v).trans (u _ _),Subtype.property _⟩

/-! The old piece is one top. It can become several tops, each inheriting the same external price guarantee. -/
structure Entire (e : Fin m ↪ Fin n) (α : Spin.Structure (Fin n)) : Prop where
  size : α.zone = Set.range e
  one : ∀ i ∈ α.zone, ∀ j ∈ α.zone, α.together i j

theorem active (e : Fin m ↪ Fin n) (b : β.zone = Set.range e) (i : Fin m) : e i ∈ β.zone :=
  by rw [b];exact ⟨i,rfl⟩

theorem full (t : Crop.Frame e β ζ) (v : ζ.zone = Set.univ) : β.zone = Set.range e := by
  rw [← Back.expansion t,v,Set.image_univ]

theorem entire (x : Entire e α) (t : Crop.Frame e α η) :
    η.zone = Set.univ ∧ ∀ i j, η.together i j := by
  refine ⟨Set.eq_univ_of_forall (fun i => t.mem.mpr (active e x.size i)),fun i j => ?_⟩
  exact t.together.mpr (x.one _ (active e x.size i) _ (active e x.size j))

theorem Motion.of_piece (x : Entire e α) (b : β.zone = Set.range e)
    (v : Carries (P ∘ e) (Q ∘ e) D₀)
    (s : ∀ i j, D₀ i j ≠ 0 → σ (e i) = σ (e j)) :
    Motion α β P Q σ (inflate e D₀) := by
  have g : Block α.zone (inflate e D₀) := by rw [x.size];exact inflate_block _ _
  have z := b.trans x.size.symm
  have h (i j) (t : β.together i j) : i ∈ α.zone := z ▸ (Spin.Structure.member t).1
  refine ⟨z,g,?_,?_,fun i j t => x.one _ (h _ _ t) _ (h _ _ (Spin.Structure.symm t)),?_⟩
  · intro i a j t
    have l := g.within t a
    rw [x.size] at l a
    obtain ⟨i,rfl⟩ := a
    obtain ⟨j,rfl⟩ := l
    rw [inflate_at] at t
    exact v i j t
  · intro i j t
    rcases (inflate_block _ _).side t with rfl|⟨⟨i,rfl⟩,⟨j,rfl⟩⟩
    · rfl
    rw [inflate_at] at t
    exact s _ _ t
  intro i j t k l u v
  exact x.one _ (g.within u (h _ _ t)) _ (g.within v (h _ _ (Spin.Structure.symm t)))

/-! The restriction of the global form and primal coordinate matrix can be read directly from the local operator. -/
theorem pull_law (e : Fin m ↪ Fin n) (h : Legal (Q ∘ e) (σ ∘ e) Q₀) :
    Legal Q σ (Q₀.pull (Crop.take F e)) := by
  intro i j u
  obtain ⟨⟨i,rfl⟩,⟨j,rfl⟩⟩ := Back.in_range u
  rw [Back.here] at u
  exact h i j u

theorem pull_support (Q₀ : Form F (Fin m → F)) (e : Fin m ↪ Fin n) :
    Inside (Set.range e) (physical (Q₀.pull (Crop.take F e))) :=
  fun _ _ t => Back.in_range t

theorem pull_slice (Q₀ : Form F (Fin m → F)) (e : Fin m ↪ Fin n) :
    (physical (Q₀.pull (Crop.take F e))).submatrix e e = physical Q₀ := by
  ext i j
  exact Back.here Q₀ e i j

theorem pull_full (t : Crop.Tracks e A₀ T₀) :
    (physical (form A₀)).submatrix e e = physical (form T₀) := by
  ext i j
  exact Back.form_at t i j

theorem pull_basis (t : Crop.Tracks e A₀ T₀) (x : Spin A₀) (u : A₀ 1 = 1)
    (y : Spin T₀) (v : T₀ 1 = 1) :
    (dual (mat A₀)).submatrix e e = dual (mat T₀) := by
  ext i j
  exact Back.mat_at x u y v t i j

structure Fits (e : Fin m ↪ Fin n)
    (A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F))
    (B : Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)) : Prop where
  ambient : Spin A
  held : Confined A (Set.range e)
  localOp : Spin B
  empty : B 1 = 1
  tracks : Crop.Tracks e A B

theorem Fits.acts (z : Fits e A₀ T₀) :
    Block (Set.range e) (dual (mat A₀)) := fixed z.held

theorem Fits.basis (z : Fits e A₀ T₀) :
    (dual (mat A₀)).submatrix e e = dual (mat T₀) :=
  pull_basis z.tracks z.ambient z.held.one z.localOp z.empty

/-! Identify each global equation by its support and its principal slice. -/
theorem lifted_dual (x : Fits e A₀ T₀) (y : Fits e A₁ T₁)
    (b : Pulls D₀ (mat T₁) (Gauge.relabel (mat T₀) G₀)) :
    dual (mat A₁) * inflate e D₀ = inflate e G₀ * dual (mat A₀) := by
  have v := inflate_block e G₀
  apply Block.recover (y.acts.same (inflate_block e D₀)) (v.same x.acts)
  rw [y.acts.slice,v.slice,x.basis,y.basis,inflate_slice,inflate_slice]
  exact duality b

theorem lifted_table (x : Fits e A₀ T₀) (y : Fits e A₁ T₁)
    (z : physical (forestForm Q₀ T₁) = transport G₀ (physical (form T₀))) :
    physical (form A₁) + transport (dual (mat A₁)) (physical (Q₀.pull (Crop.take F e))) =
      transport (inflate e G₀) (physical (form A₀)) := by
  have v := inflate_block e G₀
  refine Inside.recover ((localized y.held).add (y.acts.stays (pull_support Q₀ e)))
    (v.stays (localized x.held)) ?_
  change (physical (form A₁)).submatrix e e +
      (transport (dual (mat A₁)) (physical (Q₀.pull (Crop.take F e)))).submatrix e e = _
  rw [pull_full y.tracks,y.acts.congruent,y.basis,pull_slice,v.congruent,inflate_slice,
    pull_full x.tracks,← realized _ y.localOp y.empty]
  exact z

/-! Original pair labels agree with the global closedness tests, in both directions. -/
theorem Placed.named (d : Placed a τ₀ e) (i : Fin m) :
    ∃ b, e i = a.leg ((τ₀.name i).val,b) := by
  rcases τ₀.pairs i rfl with v|v
  · exact ⟨false,(congrArg e v).trans (d _ _)⟩
  exact ⟨true,(congrArg e v).trans (d _ _)⟩

theorem Placed.ordered (d : Placed a τ₀ e) (i : Fin m) (V : Selection p) :
    e i ∈ a.order V ↔ (τ₀.name i).val ∈ V := by
  obtain ⟨b,r⟩ := d.named i
  rw [a.real,r]
  constructor
  · rintro ⟨k,h,t,g⟩
    have j := congrArg Prod.fst (a.pair g)
    exact (show (τ₀.name i).val = k from j).symm ▸ h
  exact fun w => ⟨_,w,b,rfl⟩

theorem Placed.closed (d : Placed a τ₀ e) (t : Crop.Frame e β ζ) :
    respects (Recording.label τ₀) ζ ↔ ∀ V, β.Closed (a.order V) := by
  induction t with
  | void => exact ⟨fun _ _ => trivial,fun _ => trivial⟩
  | pair i j =>
    rw [respects,Gauge.names]
    simp only [Spin.Structure.Closed,d.ordered]
    refine ⟨fun h _ => by rw [h],fun h => Subtype.ext ?_⟩
    exact mem_singleton.mp ((h {(τ₀.name j).val}).mpr (mem_singleton_self _))
  | raise _ _ h => exact h
  | merge _ _ u v =>
    rw [respects,u,v]
    exact ⟨fun h V => ⟨h.1 V,h.2 V⟩,fun h => ⟨fun V => (h V).1,fun V => (h V).2⟩⟩

/-! Embed one rebuilt piece, carrying its external price and raw gauge certificates. -/
section
variable {c : ℕ}

theorem restore_piece (x : Entire e α) (w : Fits e A₀ T₀) (p₀ : Placed a τ₀ e)
    (v : Carries (P ∘ e) (Q ∘ e) D₀)
    (s : ∀ i j, D₀ i j ≠ 0 → σ (e i) = σ (e j))
    (g : Gauge.PairMap τ₀ G₀)
    (b : Pulls D₀ (mat T₁) (Gauge.relabel (mat T₀) G₀))
    (h : Kept (orderTag m κ₀).Known true 0 ζ (π ∘ e) (Q ∘ e) (σ ∘ e) Y₁ T₁)
    (f : ζ.zone = Set.univ) (l : Legal (Q ∘ e) (σ ∘ e) Q₀)
    (r : Spin.Blank ζ Q₀)
    (z : physical (forestForm Q₀ T₁) = transport G₀ (physical (form T₀)))
    (d : Back.Inserted e (orderTag n κ) (orderTag m κ₀) c)
    (odd : ∀ i, σ i % 2 = 1) :
    ∃ β U A₁, Crop.Frame e β ζ ∧ Kept (orderTag n κ).Known true c β π Q σ U A₁ ∧
      Shifted a α β P Q σ A₀ A₁ (inflate e G₀) (inflate e D₀) (Q₀.pull (Crop.take F e)) := by
  obtain ⟨β,U,A₁,t,k,_,j⟩ := Back.restore d h odd
  have sz := full t f
  have k' := k.taped.built
  have h' := h.taped.built
  have y : Fits e A₁ T₁ :=
    ⟨k'.operator,sz ▸ k'.confined,h'.operator,h'.confined.one,j⟩
  refine ⟨β,U,A₁,t,k,w.ambient,y.ambient,?_,?_,.of_piece x sz v s,p₀.gauge g,?_,
    lifted_dual w y b,?_,pull_law _ l,Back.blank t r,lifted_table w y z⟩
  · rw [x.size];exact w.held
  · rw [x.size];exact y.held
  · rw [x.size];exact inflate_block _ _
  rw [x.size];exact pull_support _ _

/-! The output of a single local repricing trace gives one whole piece in the global certificate. -/
theorem restore_one (x : Entire e α) (w : Fits e A₀ T₀) (p₀ : Placed a τ₀ e)
    (hst : σ ∘ e = tones m x₀.rows)
    (g : Gauge.Restitched τ₀ x₀ η (P ∘ e) π₀ (physical (form T₀)) K₀ (mat T₀)
      κ₀ (π ∘ e) (Q ∘ e) G₀)
    (d : Back.Inserted e (orderTag n κ) (orderTag m κ₀) c)
    (odd : ∀ i, σ i % 2 = 1) :
    ∃ β U A₁ D O, Kept (orderTag n κ).Known true c β π Q σ U A₁ ∧
      Shifted a α β P Q σ A₀ A₁ (inflate e G₀) D O ∧
      β.nodes = κ₀.1 ∧ (∀ V, β.Closed (a.order V)) := by
  obtain ⟨ζ,D₀,M₀,_,_,_,v,s,b,_,book⟩ := g.pending
  have shade (i j : Fin m) (u : D₀ i j ≠ 0) : σ (e i) = σ (e j) := by
    change (σ ∘ e) i = (σ ∘ e) j
    simp only [hst,tones,Branched.signs,s i j u]
  rw [← hst] at book
  obtain ⟨Y₁,T₁,Q₀,h,rfl,l,r,_,z⟩ := book.saved
  obtain ⟨β,U,A₁,t,k,y⟩ := restore_piece x w p₀ v shade g.pair b h book.full l r z d odd
  exact ⟨β,U,A₁,_,_,k,y,t.nodes.symm.trans book.size.symm,(p₀.closed t).mp book.pairs⟩

end

/-! A single top piece has no exposed external edge inside the piece. Its chart is invertible. -/
def inward (T₀ : Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)) :=
  transport (dual (mat T₀))⁻¹ (physical (form T₀))

theorem inward_eq (z : Spin T₀) (u : T₀ 1 = 1) :
    physical (form T₀) = Uncut.change (inward T₀) (mat T₀) := by
  have b := dual_unit (mat_bij z (vac_ne u)).1
  rw [linear_table,inward,transport_comp,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp b),transport_one]

theorem sole (h : Kept (orderTag m κ₀).Known r₀ 0 η π₀ P₁ σ₀ Y₁ T₀)
    (all : η.zone = Set.univ) (same : ∀ i j, η.together i j)
    (pairs : respects (Recording.label τ₀) η) (size : κ₀.1 = η.nodes) :
    Footprint r₀ κ₀ η (Recording.label τ₀) π₀ P₁ σ₀
      (physical (form T₀)) (inward T₀) (mat T₀) := by
  have k := h.taped.built
  have z : physical (matrixForm Alt.zero) = (0 : Matrix (Fin m) (Fin m) F) := by
    ext i j;exact matrix_at (Alt.zero (F:=F)) i j
  refine ⟨all,pairs,size,inward_eq k.operator k.confined.one,Y₁,T₀,matrixForm Alt.zero,
    h,rfl,?_,?_,fun i j b => (b (same i j)).elim,?_⟩
  · intro i j b;rw [matrix_at] at b;exact (b rfl).elim
  · intro i j _;rw [matrix_at];rfl
  rw [realized _ k.operator k.confined.one,z];simp [transport]

/-! Retain the restriction of the physical raw form to each original top component. -/
def RawAt (α : Spin.Structure (Fin n))
    (A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F))
    (J : Matrix (Fin n) (Fin n) F) :=
  ∀ i j, α.together i j → J i j = physical (form A) i j

theorem built_face (u : Built r₀ α π P σ P₀ A₀) :
    ∀ i j, α.together i j → ∀ k l, dual (mat A₀) i k ≠ 0 → dual (mat A₀) j l ≠ 0 →
      α.together k l := by
  induction u with
  | void => intro i j t; exact False.elim t
  | pair a b c =>
    have z := fixed (Built.pair (F:=F) (r:=r₀) a b c).confined
    intro i j t k l h g
    exact ⟨z.within h t.1,z.within g t.2⟩
  | @merge α β _ _ _ _ _ _ _ x y d f g =>
    have a := fixed x.confined
    have b := fixed y.confined
    rw [joint_map x.operator x.confined.one]
    rintro i j (t|t) k l
    · obtain ⟨v,w⟩ := Spin.Structure.member t
      rw [a.row_left b d v,a.row_left b d w]
      exact fun h u => Or.inl (f i j t k l h u)
    obtain ⟨v,w⟩ := Spin.Structure.member t
    rw [a.row_else b d (Set.disjoint_left.mp d.symm v),
      a.row_else b d (Set.disjoint_left.mp d.symm w)]
    exact fun h u => Or.inr (g i j t k l h u)
  | @raise _ _ _ _ _ _ _ _ _ h _ u v w x y z l b g _ =>
    have t := fixed (Built.raise (h:=h) u v w x y z l b g).confined
    intro i j s k m a c
    exact ⟨t.within a s.1,t.within c s.2⟩
  | adjust _ _ _ f => exact f

theorem rawAt (u : Built r₀ α π P σ P₀ A₀) (b : Spin.Blank α O) :
    RawAt α A₀ (physical (forestForm O A₀)) := by
  intro i j t
  rw [realized O u.operator u.confined.one,Matrix.add_apply,add_eq_left]
  by_contra h
  obtain ⟨k,l,g,a,w⟩ := transport_trace h
  exact w (b _ _ (built_face u i j t k l g a))

end NR53.Repair.Actual.Forest
