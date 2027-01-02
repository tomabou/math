import NR53.WideLabUpperInside

/-! Delete exactly the spent singletons, place rows first and reindex all terminal names. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.UpperFile
open Matrix Finset Skew Wedge Spin Spin.Deferred Front
variable {F : Type} [Field F] [DecidableEq F]
namespace Wave
variable {x : Wave F}
variable {r : Bool} {root ρ ρ' : Fin x.width → Fin x.width}
  {c : Upper (Fin x.width)} {π p q : Fin x.width → ℤ} {s : Fin x.width → Bool}
  {Δ : Set (Fin x.width)} {Z W : List (Fin x.width)} {w b : ℤ}
  {P₀ P₁ : FamilyOut F (Fin x.width)}
  {A C H : Form F (Fin x.width → F)}
  {A₀ A₁ : Ext F (Fin x.width → F) ≃ₗ[F] Ext F (Fin x.width → F)}
  {t y : Ext F (Fin x.width → F)}

def retain (x : Wave F) : Mem Bool :=
  tab false x.width (fun i => if x.units i then false else true)

def assign (x : Wave F) : Addresses :=
  Restart.sort x.retain x.answer.1.1.1.2.1 x.width

def shrink (x : Wave F) : Shrink F := (x.assign,x.answer.1)

abbrev left (x : Wave F) := x.shrink.width

def keys (x : Wave F) : Mem ℕ :=
  tab 0 x.left (fun i => x.shrink.pos (x.answer.2.1 (x.shrink.label i)))

def virtual (x : Wave F) : Mem Bool :=
  tab false x.left (fun i => x.cut (x.shrink.label i))

theorem Next.address
    (g : Next x c root ρ π q s P₁ A₁ C H)
    (singles : ∀ i : Fin x.width, x.units i.val = true ↔ i ∈ W) :
    ∃ e : Fin x.left ↪ Fin x.width, Assign x.shrink.1 e s ∧
      ∀ i : Fin x.width, i ∈ Set.range e ↔ i ∉ W := by
  obtain ⟨e,u,w⟩ := Restart.sorted x.retain x.answer.1.1.1.2.1 x.width
  have f : (fun i : Fin x.width => x.answer.1.1.1.2.1 i.val) = s :=
    funext g.clear.color
  rw [f] at u
  refine ⟨e,u,?_⟩
  intro i
  refine (w i).trans ?_
  rw [retain,tab_in _ _ i.isLt]
  simp [singles]

theorem Next.key
    (g : Next x c root ρ π q s P₁ A₁ C H)
    (scope : ∀ i ∉ c.zone, root i = i) (outside : ∀ i ∈ W, i ∉ c.zone)
    {e : Fin x.left ↪ Fin x.width} (z : Assign x.shrink.1 e s)
    (address : ∀ i : Fin x.width, i ∈ Set.range e ↔ i ∉ W) :
    ∃ φ : Fin x.left → Fin x.left, (∀ i, e (φ i) = root (e i)) ∧
      (∀ i : Fin x.left, x.keys i.val = (φ i).val) ∧ ∀ i, φ (φ i) = φ i := by
  have k (i : Fin x.left) : ∃ j, e j = root (e i) := by
    apply (address _).mpr
    by_cases h : e i ∈ c.zone
    · exact fun v => outside _ v (g.labels.inside g.display.clean.build h)
    rw [scope _ h]
    exact (address _).mp ⟨_,rfl⟩
  choose φ h using k
  refine ⟨φ,h,?_,fun i => e.injective ?_⟩
  · intro i
    rw [keys,tab_in _ _ i.isLt,z.addr,g.names,← h]
    exact z.pos _
  rw [h,h,g.fixed]

end Wave
end NR53.Branched.UpperFile
