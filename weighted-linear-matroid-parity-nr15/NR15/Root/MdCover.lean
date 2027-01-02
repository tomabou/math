import NR15.Root.MdPop
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Nested
open Matrix Finset Module Skew Branched
open Wedge.Recover Ledger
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

variable {O : V → FamilyOut F (Fin n)} {k : ℕ} {δ : ℤ} {η : Fin n → ℤ}
  {f : Fin n → Fin n → Prop} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r p h : ℕ} {J V₀ : Selection p} {S S' : Selection r} {a : Layout p S n} 
  {A : Mat F r p} {w : Fin p → ℤ} {L : Prices r h}


open scoped Classical
variable {R : Set (Fin n)} {i j : Fin n}

theorem within_chain (v : Synced (.refl _) B D c ρ π χ)
    (u : ∀ g, Confined (U g) (B.area g)) (l : List V) :
    WithinAxes (Ledger.chain B U D l) c.hidden := by
  induction l with
  | nil => exact fun _ _ _ h => h
  | cons g l ih =>
    have y : B.area g ⊆ c.hidden := fun i h => (v.hidden i).mpr ⟨g,h⟩
    exact (((u g).inside.chain (v.valid g).held.stays).more y).chain ih

theorem History.axes (v : History f k c ρ π χ E η δ) :
    WithinAxes E c.hidden := by
  induction v with
  | base => exact fun _ _ _ h => h
  | atop s _ _ h _ _ z _ ih =>
    exact (ih.more (z.below s.zone h)).chain (within_chain h s.off _)

/-- Outside the surviving axes, discard the stored prices too. -/
def zeroAt (R : Set (Fin n)) (p : Fin n → ℤ) := fun i => if i ∈ R then p i else 0

def shut (R : Set (Fin n)) (A : Form F (Fin n → F)) :=
  localForm (.refl _) R A

theorem shut_in (u : i ∈ R) (v : j ∈ R) :
    (shut R M).val (axis F i) (axis F j) = M.val (axis F i) (axis F j) :=
  local_entry (e:=.refl _) (i:=i) (j:=j) u v

theorem shut_out (u : i ∉ R) : (shut R M).val (axis F i) = 0 :=
  local_off (.refl _) _ _ u

theorem zeroAt_in (h : i ∈ R) : zeroAt R π i = π i := ite_eq_left h

theorem shut_legal (v : Legal π χ M) :
    Legal (zeroAt R π) χ (shut R M) :=
  local_legal (e:=.refl _) (fun j _ => ⟨j,rfl⟩) v (fun _ h => ⟨(zeroAt_in h).symm,rfl⟩)

theorem shut_blank (v : Blank c.full M) : Blank c.full (shut R M) := by
  intro i j t
  by_cases a : i ∈ R
  · by_cases b : j ∈ R
    · exact (shut_in a b).trans (v _ _ t)
    rw [Form.skew,shut_out b,LinearMap.zero_apply,neg_zero]
  rw [shut_out a,LinearMap.zero_apply]

theorem History.cut (v : History f k c ρ π χ E η δ) (g : c.hidden ⊆ R) :
    History f k c ρ (zeroAt R π) χ E (zeroAt R η) δ := by
  cases v with
  | base t => exact .base t
  | @atop V _ _ c d k δ E ρ θ π₀ π χ η B Γ U D O l z p a h o t u y =>
    have m : zeroAt R (blend (.refl _) c η π) = blend (.refl _) c η (zeroAt R π) := by
      funext i
      by_cases r : i ∈ c.hidden
      · rw [zeroAt_in (g r),blend_hidden r,blend_hidden r]
      simp [zeroAt,blend_ordinary r]
    rw [m]
    refine .atop z p a ⟨h.valid,?_,h.all⟩ o t u y
    intro b
    obtain ⟨l,β,f,w⟩ := h.hit b
    exact ⟨l,β,f,w.reach,w.zone,w.pin,
      fun i r => (zeroAt_in (g (f.below r))).trans (w.fee i r),w.hue⟩

theorem shut_value (s : Upper.Build true c ρ π τ χ Q A₀)
    (d : c.zone ⊆ R) (x : Ext F (Fin n → F)) (w : OnAxes R x) :
    scalarRow (forestForm (shut R M) A₀) x = scalarRow (forestForm M A₀) x := by
  rw [reads_eq s.operator s.confined.one,reads_eq s.operator s.confined.one,
    (s.confined.inside d w).form_eq (A:=shut R M) (B:=M) (fun _ a _ b => shut_in a b)]

theorem shut_away (s : Upper.Build true c ρ π τ χ Q A₀)
    (d : c.zone ⊆ R) (i j : Fin n) (h : i ∉ R) :
    (forestForm (shut R M) A₀).val (axis F i) (axis F j) = 0 := by
  have m : i ∉ c.zone := mt (fun a => d a) h
  rw [forestForm,form_apply,LinearEquiv.trans_apply,pairing_apply]
  change vac ((shut R M).C (A₀ (basisElt F i * basisElt F j)))/_ = _
  rw [s.confined.remote i m,basisElt,Form.expand,shut_out h,map_zero,LinearMap.zero_apply,
    add_zero,map_mul,vac_gen,zero_mul,zero_div]

theorem shut_square (s : Upper.Build true c ρ π τ χ Q A₀)
    (d : c.zone ⊆ R) (i j : Fin n) :
    Spin.physical (forestForm (shut R M) A₀) i j =
      if i ∈ R ∧ j ∈ R then Spin.physical (forestForm M A₀) i j else 0 := by
  change (forestForm (shut R M) A₀).val (axis F i) (axis F j) =
    if i ∈ R ∧ j ∈ R then (forestForm M A₀).val (axis F i) (axis F j) else 0
  split
  next h =>
    have x : OnAxes R (basisElt F i * basisElt F j) := by
      simpa only [mul_one] using (((OnAxes.unit (F:=F) (S:=R)).left h.2).left h.1)
    have y : A₀ 1 = 1 := s.confined.one
    rw [forestForm,forestForm,form_apply,form_apply,LinearEquiv.trans_apply,
      LinearEquiv.trans_apply,LinearEquiv.trans_apply,LinearEquiv.trans_apply,y,
      pairing_apply,pairing_apply,pairing_apply,pairing_apply,Form.one,Form.one]
    exact congrArg (fun v => v / vac (1 : Ext F (Fin n → F)))
      ((s.confined.inside d x).form_eq (A:=shut R M) (B:=M)
        (fun _ a _ b => shut_in a b) |> congrArg vac)
  next h =>
    by_cases u : i ∈ R
    · rw [Form.skew,shut_away s d _ _ (fun g => h ⟨u,g⟩),neg_zero]
    exact shut_away s d _ _ u

theorem Scene.shut (s : Scene A w L J a c ρ π τ χ Q A₀ M E η)
    (v : History (mates a) k c ρ π χ E η δ)
    (inside : c.zone ⊆ R) (unit : ∀ j, a.unit j ∈ R) :
    Scene A w L J a c ρ (zeroAt R π) (zeroAt R τ) χ Q A₀ (Nested.shut R M) E (zeroAt R η) := by
  have leg (i) : a.leg i ∈ R := inside (by rw [s.space.cover];exact ⟨i,rfl⟩)
  refine ⟨s.space,.adjust s.build s.odd ?_,s.odd,s.uniform,shut_legal s.legal,?_,
    ⟨?_,?_⟩,?_⟩
  · intro i g
    exact ⟨(zeroAt_in (inside g)).symm,(zeroAt_in (inside g)).symm,rfl,rfl⟩
  · intro i g
    simp only [zeroAt,s.outside i g]
  · intro i
    rw [zeroAt_in (leg _),zeroAt_in (leg _)]
    exact s.prices.pair i
  · intro j
    exact (zeroAt_in (unit _)).trans (s.prices.solo _)
  intro T U z X m h
  have y : ∀ i ∈ X, i ∈ R := by
    intro i e
    have r : i ∈ a.domain T U := h ▸ e
    rcases List.mem_append.mp r with r|r
    · obtain ⟨j,_,b,rfl⟩ := a.real.mp r
      exact leg _
    obtain ⟨j,_,rfl⟩ := a.single.mp r
    exact unit _
  have t := v.axes (c.hidden_subset.trans inside) (term_in (F:=F) y)
  erw [show reads (forestForm (Nested.shut R M) A₀) E (term F X) =
    reads (forestForm M A₀) E (term F X) from shut_value s.build inside _ t]
  exact s.real T U z X m h

end NR53.Wedge.Spin.Deferred.Nested
