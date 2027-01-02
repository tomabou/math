import NR15.Root.MdPrep
import NR15.Root.MdGround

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

/-- The older virtual layer is a disjoint collection of leaves of the
current frozen bodies. It need not retain its old tree above those leaves. -/
structure Covers (Γ : V → Upper (Fin n)) (d : Upper (Fin n)) : Prop where
  site : ∀ l β, d.Site l β ↔ ∃ g, (Γ g).Site l β
  part : ∀ i, i ∈ d.hidden ↔ ∃ g, i ∈ (Γ g).hidden

theorem Fills.sites (f : Fills Γ c d S₀) :
    d.Site l β ↔ ∃ g ∈ S₀, (Γ g).Site l β := by
  induction f with
  | real => simp [Upper.Site]
  | cut => simp [Upper.Site]
  | merge _ _ _ e h =>
    rw [Upper.Site,e,h]
    simp only [mem_union]
    grind
  | rise _ e => exact e

theorem Fills.hides (f : Fills Γ c d S₀) (i : Fin n) :
    i ∈ d.hidden ↔ ∃ g ∈ S₀, i ∈ (Γ g).hidden := by
  induction f with
  | real => simp [Upper.hidden]
  | cut => simp [Upper.hidden]
  | merge _ _ _ e h =>
    rw [Upper.hidden,Set.mem_union,e,h]
    simp only [mem_union]
    grind
  | rise _ e => exact e

theorem Fills.covers (f : Fills Γ c d univ) : Covers Γ d :=
  ⟨fun _ _ => f.sites.trans (by simp),fun i => (f.hides i).trans (by simp)⟩

theorem Covers.hidden (u : Covers Γ c) (v : Covers Γ d) : c.hidden = d.hidden :=
  Set.ext (fun i => (u.part i).trans (v.part i).symm)

theorem Covers.below (u : Covers Γ d) (zone : ∀ g, (Γ g).zone = B.area g)
    (h : Synced (.refl _) B D c ρ π χ) : d.hidden ⊆ c.hidden := by
  intro i m
  obtain ⟨g,w⟩ := (u.part i).mp m
  exact (h.hidden i).mpr ⟨g,by rw [← zone g];exact (Γ g).hidden_subset w⟩

theorem synced_like {V' : Type} [Fintype V'] [DecidableEq V'] {Θ : V' → Upper (Fin n)}
    (u : Covers Θ c) (v : Covers Θ d) (h : Synced (.refl _) B D c ρ π χ)
    (z : ∀ i ∈ c.hidden, ρ i = φ i ∧ π i = π₁ i ∧ χ i = χ₂ i) :
    Synced (.refl _) B D d φ π₁ χ₂ := by
  have x := h.agree z
  refine ⟨x.valid,?_,fun i t => x.all i (by rwa [u.hidden v])⟩
  intro g
  obtain ⟨l,β,k,w⟩ := x.hit g
  exact ⟨l,β,(v.site _ _).mpr ((u.site _ _).mp k),w⟩

theorem flat (e : Entire c) : blend (.refl _) c π₀ π = π :=
  funext fun i => blend_ordinary (e i)

theorem blend_twice (eq : c.hidden = d.hidden) :
    blend (.refl _) c (blend (.refl _) c π₀ π) π₁ = blend (.refl _) d π₀ π₁ := by
  classical
  funext i
  by_cases h : i ∈ c.hidden
  · rw [blend_hidden h,Function.Embedding.refl_apply,blend_hidden h,blend_hidden (eq ▸ h)]
  rw [blend_ordinary h,blend_ordinary (eq ▸ h)]

theorem blend_over (t : d.hidden ⊆ c.hidden) (u : ∀ i ∉ d.hidden, π₁ i = π₀ i) :
    blend (.refl _) d π₁ (blend (.refl _) c π₀ π) = blend (.refl _) c π₁ π := by
  funext i
  by_cases h : i ∈ d.hidden
  · rw [blend_hidden h,blend_hidden (t h)]
  rw [blend_ordinary h]
  by_cases w : i ∈ c.hidden
  · rw [blend_hidden w,blend_hidden w]
    exact (u i h).symm
  rw [blend_ordinary w,blend_ordinary w]

variable {O : V → FamilyOut F (Fin n)} {k : ℕ} {δ : ℤ} {η : Fin n → ℤ}
  {f : Fin n → Fin n → Prop}
  {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}

/-- In a synchronous period only the newest log is mutable.
The parent below it is suspended, so its log, prices and pins can be kept
in the coordinates of the same original (non-cropped) frame. -/
inductive History (f : Fin n → Fin n → Prop) : ℕ → Upper (Fin n) → (Fin n → Fin n) →
    (Fin n → ℤ) → (Fin n → ℤ) → Op → (Fin n → ℤ) → ℤ → Prop where
  | base {c : Upper (Fin n)} {ρ : Fin n → Fin n} {π χ : Fin n → ℤ} (e : Entire c) : History f 0 c ρ π χ (LinearEquiv.refl F _) π 0
  | atop {V : Type} [Fintype V] [DecidableEq V] {c d : Upper (Fin n)} {k : ℕ} {δ : ℤ} {E : Op}
      {ρ θ : Fin n → Fin n} {π₀ π χ η : Fin n → ℤ}
      {B : Base V n} {Γ : V → Upper (Fin n)} {U : V → Op}
      {D : V → Act F n} {O : V → FamilyOut F (Fin n)} {l₀ : List V}
      (s : Saved B θ π₀ Γ U O) (pairs : ∀ g, (Γ g).full.Pairs f)
      (path : Lineage B D) (h : Synced (.refl _) B D c ρ π χ)
      (order : l₀.Nodup) (all : l₀.toFinset = univ)
      (z : Covers Γ d) (b : History f k d θ π₀ B.side E η δ) :
      History f (k+1) c ρ π χ (E.trans (Ledger.chain B U D l₀))
        (blend (.refl _) c η π) (δ + ∑ g, Ledger.amounts B D g)

namespace History
variable (v : History f k c ρ π χ E η δ)
include v

theorem ordinary_prices (i : Fin n) (t : i ∉ c.hidden) : η i = π i := by
  cases v with
  | base => rfl
  | atop => exact blend_ordinary t

theorem commute : Commutes c.hidden E := by
  induction v with
  | base => intro _ _ _;rfl
  | atop s _ _ h _ _ z _ ih =>
    exact ih.trans (commutes_chain h s.off _) (z.below s.zone h)

theorem rehang {V' : Type} [Fintype V'] [DecidableEq V'] {Θ : V' → Upper (Fin n)}
    (u : Covers Θ c) (y : Covers Θ d)
    (eq : ∀ i ∈ c.hidden, ρ i = φ i ∧ π i = π₁ i ∧ χ i = χ₂ i) :
    History f k d φ π₁ χ₂ E (blend (.refl _) c η π₁) δ := by
  cases v with
  | base e =>
    rw [flat e]
    exact .base (fun i => by rw [← u.hidden y];exact e i)
  | atop s p w h o a z b =>
    rw [blend_twice (u.hidden y)]
    exact .atop s p w (synced_like u y h eq) o a z b

theorem expose (w : Covers Γ c) (a : Fills Γ d a₁ univ) :
    History f k a₁ ρ (blend (.refl _) d π π₁) (blend (.refl _) d χ χ₂)
      E (blend (.refl _) d η π₁) δ := by
  have t : c.hidden ⊆ d.hidden := (w.hidden a.covers).subset.trans a.enclosed
  rw [← blend_over t (fun i h => v.ordinary_prices i h)]
  apply v.rehang w a.covers
  intro i h
  rw [blend_hidden (t h),blend_hidden (t h)]
  exact ⟨rfl,rfl,rfl⟩

end History



variable {O : V → FamilyOut F (Fin n)} {k : ℕ} {δ : ℤ} {η : Fin n → ℤ}
  {f : Fin n → Fin n → Prop} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r p h : ℕ} {J V₀ : Selection p} {S S' : Selection r} {a : Layout p S n} 
  {A : Mat F r p} {w : Fin p → ℤ} {L : Prices r h}

theorem Signal.base (q : Signal c ρ φ π χ R T Y W H) (e : Entire c)
    (rep : Branched.Represents A J S a R) (sub : S' ⊆ S)
    (vis : ∀ i, i ∈ a.used V₀ S' ↔ i ∈ Y++W ∧ i ∉ c.hidden) :
    Branched.Represents A (J ∆ V₀) S' (a.restrict sub) T := by
  let b : Base Empty n := ⟨Empty.elim,Empty.elim,fun x => Empty.elim x,
    χ,fun x => Empty.elim x,fun x => Empty.elim x⟩
  let u : Empty → Op := Empty.elim
  let D := starter F b
  have z : Synced (.refl _) b D c ρ π χ :=
    ⟨fun g => Empty.elim g,fun g => Empty.elim g,fun i h => (e i h).elim⟩
  have off : ∀ g, Confined (u g) (b.area g) := fun g => Empty.elim g
  have a₀ : Commutes c.hidden (LinearEquiv.refl F _) := fun _ _ _ => rfl
  obtain ⟨_,_,_,_,b'⟩ := q.advance off List.nodup_nil (fun g => Empty.elim g)
    z (traced F b) a₀ rep sub vis
  exact b'

theorem History.advance (v : History f k c ρ π χ E η δ) (q : Signal c ρ φ π χ R T Y W H)
    (rep : Branched.Represents A J S a (R.comp E.toLinearMap)) (sub : S' ⊆ S)
    (vis : ∀ i, i ∈ a.used V₀ S' ↔ i ∈ Y++W ∧ i ∉ c.hidden) :
    ∃ E' δ', History f k c φ (twist (Y++W) π) (twist (Y++W) χ) E'
        (twist (a.used V₀ S') η) δ' ∧
      Branched.Represents A (J ∆ V₀) S' (a.restrict sub) (T.comp E'.toLinearMap) ∧
      weight π (Y++W) = δ' - δ + weight η (a.used V₀ S') := by
  cases v with
  | base e =>
    have p := (List.perm_ext_iff_of_nodup (a.fresh V₀ S') q.nodup).mpr
      (fun i => (vis i).trans (and_iff_left (e i)))
    have eq : twist (a.used V₀ S') π = twist (Y++W) π := by
      funext i
      simp only [twist,p.mem_iff]
    rw [eq]
    refine ⟨_,_,.base e,q.base e rep sub vis,?_⟩
    rw [sub_self,zero_add]; exact List.Perm.sum_eq (p.symm.map π)
  | atop s pa path h order all z b =>
    have off : Commutes c.hidden _ := fun X m =>
      b.commute X (fun i g t => m i g (z.below s.zone h t))
    obtain ⟨D',act,path',h',rep'⟩ := q.advance s.off order
      (fun g => List.mem_toFinset.mp (by rw [all];exact mem_univ _)) h path off rep sub vis
    rw [← Ledger.blend_rotate vis]
    refine ⟨_,_,.atop s pa path' h' order all z b,rep',?_⟩
    rw [add_sub_add_left_eq_sub]
    exact act.total_cost h h'.valid order (by
      ext g; simp only [List.mem_toFinset, mem_univ, iff_true]
      exact List.mem_toFinset.mp (by rw [all];exact mem_univ _)) q.nodup q.outside (a.fresh _ _) vis _

/-- Real costs are double-counted so virtual actions may have odd local fees. -/
def account (w : Fin p → ℤ) (L : Prices r h) (J : Selection p) (S : Selection r) (δ : ℤ) :=
  2 * potential w L J S + δ

theorem balance (q : Rates a J w L η) (sub : S' ⊆ S) {δ' : ℤ}
    (m : weight π (Y++W) = δ' - δ + weight η (a.used V₀ S')) :
    account w L (J ∆ V₀) S' δ' = account w L J S δ + weight π (Y++W) := by
  rw [Layout.used,BlockStep.append_cost η,q.fee,q.block sub] at m
  unfold account
  unfold NR53.slack at m
  omega

end NR53.Wedge.Spin.Deferred.Nested
