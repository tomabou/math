import NR53.WideLabTrialOutside
import NR53.WideLabTrialMarked

/-! A stamped lower tree records the same operator as the entry equation. -/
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
  {r t ℓ : ℕ} {l : ℤ} {u : Ids} {flags : Mem Bool}
  {Y X : Type} {J : Type*} {T : J → ℝ}
variable {d : Patch F} {z : Palette} {y : Leaf F} {p₀ : Mem ℤ}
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
open Branched.Rescan.Period Front Phys Phys.Bands.Level
variable {x : Cabinet F} {C : Matrix (Fin n) (Fin n) F}
  {root : Fin n → Fin n} {a₀ : Tables} {D₀ H₀ : ℕ}
open Packing Phys.Reader Skew.Hubs Wedge.Recover Recovery
variable {stack : IndexStack F} {R : Region} {ν : V → R.H} {d₀ : V → ℕ}
  {p₁ : ℕ} {τ₀ : Fin n → Fin p₁ → Prop} {P : V → Tagged F (Fin n) (Fin p₁)}
variable {π₀ : Fin n → ℤ} {γ : V → Spin.Structure (Fin n)}
  {U : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
variable {κ₀ : Archive F (Fin n)} {start : V → ℕ}

theorem examined
    {g₀ : Fin n} {p : Fin n → ℤ} {Q₀ : Tagged F (Fin n) (Fin p₁)}
    {o₀ : ℕ} {β : Spin.Structure (Fin n)}
    (u : StoredCard (Probe κ₀ π₀ s C) o₀ τ₀ Q₀ L g₀ π₀ p s β G) :
    Crop.Card τ₀ Q₀ L g₀ π₀ p s β G := by
  obtain ⟨a,b,c,d,f,g,h,t⟩ := u
  exact ⟨a,b,c,d,f,g,h.built,t⟩

structure Shelves (B : Base V n) (C : Matrix (Fin n) (Fin n) F)
    (root : Fin n → Fin n) (π₀ : Fin n → ℤ)
    (τ₀ : Fin n → Fin p₁ → Prop) (P : V → Tagged F (Fin n) (Fin p₁))
    (γ : V → Spin.Structure (Fin n)) (U : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F))
    (κ₀ : Archive F (Fin n)) (start : V → ℕ) : Prop where
  stored : ∀ g, StoredCard (Probe κ₀ π₀ B.side C) (start g) τ₀ (P g)
      (B.area g) (B.axis g) π₀ (B.price g) B.side (γ g) (U g)
  stamp : ∀ g, Collect.Stamp κ₀ (start g) root (B.area g) (B.axis g) (γ g)

def Tracings (B : Base V n) (x : Cabinet F) (C : Matrix (Fin n) (Fin n) F)
    (root : Fin n → Fin n) (a : Tables)
    (τ₀ : Fin n → Fin p₁ → Prop) (P : V → Tagged F (Fin n) (Fin p₁))
    (γ : V → Spin.Structure (Fin n)) (U : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)) :=
  ∃ start, Shelves B C root (leafPrice n x) τ₀ P γ U (Hidden.originalArchive n a x) start

/-! All archived presentations induce exactly the same local operator. The inverse certificate determines its one-axis part and the old matrix determines its two-axis part. -/
theorem Witness.back {T' : Fin n → Fin n → F} (h : Projection.Inverse x C root r D₀ H₀ T')
    (a : Anchored B x r D₀ H₀ d₀)
    (w : Witness B x C root d₀ γ U) (z : Original B P τ₀ π₀ γ U)
    (g : V) (i : Fin n) :
    mat (U g) (if i ∈ B.area g then T' i else axis F i) = axis F i := by
  have v := z.confined g
  by_cases k : i ∈ B.area g
  · rw [ite_eq_left k]
    obtain ⟨_,u,t,y⟩ := w g
    rw [a.region] at k t
    refine Eq.trans (((h i).inside (a.cuts g) k).same
      (M:=mat (U g)) (N:=colsMap u) ?_) ((h i).back (a.cuts g) k u t)
    intro l x
    rw [colsMap_axis]
    rw [← a.region] at x
    exact sampled_first v y _ x
  rw [ite_eq_right k]
  have y := v.keep k
  rw [basisElt,unit_gen (z.spin g) v.one] at y
  simpa only [first_atom] using congrArg firstVec y

theorem Witness.canonical
    {γ' : V → Spin.Structure (Fin n)}
    {U' : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
    (a : Anchored B x r D₀ H₀ d₀) (q : Verified x C root s) (b : r ≤ n)
    (w : Witness B x C root d₀ γ U) (z : Original B P τ₀ π₀ γ U)
    (w' : Witness B x C root d₀ γ' U') (z' : Original B P τ₀ π₀ γ' U') :
    U = U' := by
  obtain ⟨T,h⟩ := Projection.inverse_exists q b D₀ H₀
  funext g
  have v := z.confined g
  have v' := z'.confined g
  let M := middle (z.spin g) (vac_ne v.one)
  let N := middle (z'.spin g) (vac_ne v'.one)
  have m : M.symm = N.symm := by
    have p : M.symm.toLinearMap = N.symm.toLinearMap := by
      apply (Pi.basisFun F (Fin n)).ext
      intro i
      rw [Pi.basisFun_apply]
      change M.symm (axis F i) = N.symm (axis F i)
      exact (M.symm_apply_eq.mpr (w.back h a z g i).symm).trans
        (N.symm_apply_eq.mpr (w'.back h a z' g i).symm).symm
    exact LinearEquiv.ext (LinearMap.congr_fun p)
  have d : form (U g) = form (U' g) := by
    obtain ⟨_,_,_,y⟩ := w g
    obtain ⟨_,_,_,y'⟩ := w' g
    apply form_ext
    intro i j
    by_cases k : i ∈ B.area g
    · by_cases l : j ∈ B.area g
      · rw [sampled_second v y i k j l,sampled_second v' y' i k j l]
      rw [Form.skew,Form.skew (form (U' g))]
      exact congrArg Neg.neg ((v.off l i).trans (v'.off l i).symm)
    exact (v.off k j).trans (v'.off k j).symm
  exact (assembled_eq (z.spin g) v.one).symm.trans
    ((congrArg₂ assembled d (congrArg LinearEquiv.symm m)).trans
      (assembled_eq (z'.spin g) v'.one))

/-! The lower layout is fixed by the old records even if the algebraic witness chosen at initialization was different. -/
def TaggedRanges (B : Base V n) (x : Cabinet F) (C : Matrix (Fin n) (Fin n) F)
    (root : Fin n → Fin n) (a : Tables)
    (τ₀ : Fin n → Fin p₁ → Prop) (P : V → Tagged F (Fin n) (Fin p₁))
    (γ : V → Spin.Structure (Fin n)) (U : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)) :=
  ∃ start, Shelves B C root (leafPrice n x) τ₀ P γ U (Hidden.originalArchive n a x) start ∧
    ∀ g, Collect.Limits (Hidden.originalArchive n a x) (start g) (start g+(γ g).nodes) (B.area g)

set_option maxHeartbeats 1600000 in
theorem Recipe.paginated (a : Recipe B x C root s r p₁ D₀ H₀ stack d₀ τ₀ R ν P)
    (id : Credentials.Identifies τ₀ root) (b : x.1.1.1.1.1 = (n,r)) :
    ∃ γ U, Original B P τ₀ (leafPrice n x) γ U ∧ Witness B x C root d₀ γ U ∧
      TaggedRanges B x C root (tables n r D₀ H₀ x) τ₀ P γ U := by
  have v := a.verified
  have col := a.color
  subst s
  let κ := Hidden.originalArchive n (tables n r D₀ H₀ x) x
  have q (g : V) : ∃ α A₀ o₀, StoredCard (Probe κ (leafPrice n x) B.side C) o₀ τ₀ (P g)
      (B.area g) (B.axis g) (leafPrice n x) (B.price g) B.side α A₀ ∧
      Collect.Stamp κ o₀ root (B.area g) (B.axis g) α ∧
      Collect.Limits κ o₀ (o₀+α.nodes) (B.area g) ∧
      ∃ u, Phys.Tree C root (past x (d₀ g)) (B.axis g) (B.area g) u ∧
        Spin.Samples (B.area g) A₀ u C := by
    obtain ⟨d,_,_,_,u,h,c,_,_,_,f,_⟩ := a.load g
    rw [a.anchors.region g] at f ⊢
    obtain ⟨_,_,_,_,old⟩ := v.branch h.member
    have z := Credentials.certified id v.pairs v.odd (a.book.records g) h.raw old
    cases h.loaded with
    | flat _ _ e _ =>
      have pos := length_pos (v.heights _) (a.anchors.cuts g).1.edge
      rw [length_past x (B.axis g),e _ h.member] at pos
      omega
    | @high _ _ _ _ _ D t _ _ _ m p a₀ y low _ _ =>
      obtain ⟨u',w⟩ := h.raw.opened a₀ y
      have f₀ := Hidden.find_lined v a.rows b a.anchors.side (a.anchors.cuts g)
        m p a₀ y low w old
      have eq (i) (y : i ∈ cell x (d₀ g) (B.axis g)) : D.price i = B.price g i :=
        (inside_price y _ (m i y) (p i y)).trans (a.anchors.price _ _ (by
          rw [a.anchors.region]
          exact y))
      rw [c] at f
      obtain ⟨α,U,o,k,t,r',w'⟩ := f₀.store v.odd h.member y w eq (f 1 (by decide)) z
      exact ⟨α,U,o,k,t,r',u,h.raw,w'⟩
  choose γ U o' f using q
  exact ⟨γ,U,⟨v.odd,fun i => examined (f i).1⟩,
    (fun i => ⟨(f i).2.1.pairs,(f i).2.2.2⟩),
    o',⟨fun i => (f i).1,fun i => (f i).2.1⟩,fun i => (f i).2.2.1⟩

theorem Recipe.reconstruct (a : Recipe B x C root s r p₁ D₀ H₀ stack d₀ τ₀ R ν P)
    (id : Credentials.Identifies τ₀ root) (b : x.1.1.1.1.1 = (n,r))
    (u : Original B P τ₀ (leafPrice n x) γ U)
    (w : Witness B x C root d₀ γ U) :
    ∃ γ', Original B P τ₀ (leafPrice n x) γ' U ∧ Witness B x C root d₀ γ' U ∧
      TaggedRanges B x C root (tables n r D₀ H₀ x) τ₀ P γ' U := by
  obtain ⟨γ',U',k,j,h⟩ := a.paginated id b
  obtain rfl := Witness.canonical a.anchors a.verified a.rows w u j k
  exact ⟨γ',k,j,h⟩

end Ledger

end NR53.Wedge.Spin.Deferred
