import NR15.Root.MdTrust
import NR53.WideLabTrialColumn
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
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


open Columns Branched

def plain : Spin.Structure (Fin m) → Spin.Structure (Fin m)
  | .void => .void
  | .pair i j => .pair i j
  | .merge a b => .merge (plain a) (plain b)
  | .stretchBy _ a => plain a

@[simp] theorem plain_nodes (a : Spin.Structure (Fin m)) :
    (plain a).nodes = 0 := by
  induction a <;> simp_all [plain,Spin.Structure.nodes]
@[simp] theorem plain_zone (a : Spin.Structure (Fin m)) :
    (plain a).zone = a.zone := by
  induction a <;> simp_all [plain,Spin.Structure.zone]

def shadow : Upper (Fin m) → Spin.Structure (Fin m)
  | .real a => a
  | .cut _ a => plain a
  | .merge c d => .merge (shadow c) (shadow d)
  | .rise l c => .stretchBy l (shadow c)

@[simp] theorem shadow_nodes (a : Upper (Fin m)) :
    (shadow a).nodes = a.nodes := by
  induction a <;> simp_all [shadow,Spin.Structure.nodes,Upper.nodes]
@[simp] theorem shadow_zone (a : Upper (Fin m)) :
    (shadow a).zone = a.zone := by
  induction a <;> simp_all [shadow,Spin.Structure.zone,Upper.zone,Upper.full]

def skeleton (Γ : V → Upper (Fin m)) (g : V) := shadow (Γ g)

theorem rebuild (u : Ledger.Sequence (skeleton Γ) top bottom time o₀ idx c β S₀) :
    ∃ d, Schedule Γ top bottom time o₀ idx c d S₀ ∧ shadow d = β := by
  induction u with
  | real t => exact ⟨_,.real t,rfl⟩
  | cut q h w =>
    rw [skeleton,shadow_zone] at q
    exact ⟨_,.cut q h w,rfl⟩
  | merge _ _ d h f =>
    obtain ⟨a,v,rfl⟩ := h
    obtain ⟨b,w,rfl⟩ := f
    rw [shadow_nodes] at w
    exact ⟨_,.merge v w d,rfl⟩
  | rise _ z h =>
    obtain ⟨a,v,rfl⟩ := h
    rw [shadow_nodes] at z
    exact ⟨_,.rise v z,rfl⟩

theorem Storage.directory (z : Storage B D θ π₀ Γ U P) :
    Directory (skeleton Γ) B.axis B.rank where
  axis g := by rw [skeleton,shadow_zone,z.zone];exact B.mem g
  eq g h p := by rw [skeleton,shadow_zone,z.zone] at p;exact B.eq (B.mem g) p
  inj _ _ p := B.injective (Fin.ext p)

variable {door : V → ℕ}
theorem Storage.column (z : Storage B D θ π₀ Γ U P)
    (h : Synced (.refl _) B D c ρ π χ)
    (b : Upper.Kept κ.Known r₀ 0 c ρ π τ χ Q A₀)
    (count : κ.count = c.nodes) (f : First κ B.axis door)
    (tim : ∀ l a, c.Site l a → ∀ g, B.axis g ∈ a.zone → time g = l) :
    ∃ d a, Upper.Align.Motion c d ∧
      Schedule Γ (post (skeleton Γ) door) (inset (skeleton Γ) door B.rank) time 0 0 d a univ ∧
      post (skeleton Γ) door c.nodes = a.nodes := by
  have tags : Columns.Sites (skeleton Γ) B.rank time (Columns.lookup (skeleton Γ) B.rank) c := by
    intro l a v
    obtain ⟨g,p⟩ := h.cover b.clean.build _ _ v
    have e₀ : a.zone = (skeleton Γ g).zone := by
      rw [skeleton,shadow_zone,z.zone]
      exact Set.ext (fun i => (p.zone i).symm)
    exact ⟨g,e₀,tim l a v g (by rw [e₀]; exact z.directory.axis _),
      (z.directory.lookup_eq e₀).symm⟩
  obtain ⟨d,a,S,m,u,v⟩ := z.directory.index f ⟨_,_,_,_,_,_,_,b⟩ tags count
     (fun g => (h.hidden _).mpr ⟨g,B.mem g⟩)
  obtain ⟨a,q,rfl⟩ := rebuild u
  have m₀ := q.filled.all z (h.moved m)
  rw [shadow_nodes] at v
  subst S
  exact ⟨d,a,m,q,v⟩

theorem pairs_switch {R : Fin m → Fin m → Prop} (u : Upper.Align.Motion c d) :
    c.full.Pairs R ↔ d.full.Pairs R := by
  induction u with
  | stay => rfl
  | next _ _ a b => exact a.trans b
  | join _ _ a b => exact and_congr a b
  | lift _ a => exact a
  | unit => simp [Upper.full,Spin.Structure.Pairs]
  | rotate => simp [Upper.full,Spin.Structure.Pairs,and_assoc]
  | trade => simp [Upper.full,Spin.Structure.Pairs,and_right_comm]

variable {r p h : ℕ} {J : Selection p} {S : Selection r} {a : Layout p S m}
  {A : Mat F r p} {w : Fin p → ℤ} {L : Prices r h} {E : Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)} {η : Fin m → ℤ}

theorem Scene.moved (s : Scene A w L J a c ρ π τ χ Q A₀ H E η)
    (b : Upper.Kept κ.Known true 0 c ρ π τ χ Q A₀)
    (u : Upper.Align.Motion c d) :
    Scene A w L J a d ρ π τ χ Q A₀ H E η :=
  ⟨⟨u.props.1.symm.trans s.space.cover,(pairs_switch u).mp s.space.pairs⟩,
    (u.keeps F b).clean.build,s.odd,(u.props.2.2.2.2.2 _).mp s.uniform,s.legal,
    fun i e => s.outside i (u.props.1 ▸ e),s.prices,s.real⟩

theorem blended (u : Upper.Align.Motion c d) :
    blend (.refl _) d η π = blend (.refl _) c η π := by
  unfold blend; rw [u.props.2.1]

end NR53.Wedge.Spin.Deferred.Nested
