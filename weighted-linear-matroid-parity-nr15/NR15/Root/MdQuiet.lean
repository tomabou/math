import NR15.Root.MdSilent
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



variable {cards : V → Ticket F n} {a₀ : Ticket F n}
variable {O : V → FamilyOut F (Fin n)}


variable {μ : Archive F (Fin n)} {f : ℕ → ℕ} {i : ℕ}



variable {start : V → ℕ} {C : Matrix (Fin n) (Fin n) F}


variable {J : Set (Fin n)}
open Replace.Adaptive

/-- The dormant slot still has a valid probe under the collapsed forest. -/
theorem Silent.focus
    (q : Silent μ θ π χ Γ start time cards o c S₀ Q A₀)
    (h : Freeze Γ time cards π π₁ ρ) (odd : ∀ i, χ i % 2 = 1)
    (fit : FitsInside c.full A₀ C) (pre : Spin G₀) (co : Confined G₀ J)
    (dis : Disjoint J c.zone) (showing : μ.Shows o G₀) (e : g ∈ S₀) :
    Lock μ (start g) (Γ g) θ π χ (time g) (cards g) ∧
      ∃ G J, Spin G ∧ Confined G J ∧ Disjoint J (Γ g).zone ∧ μ.Shows (start g) G := by
  induction q generalizing G₀ J with
  | void => simp at e
  | chosen k u =>
    obtain rfl := mem_singleton.mp e
    exact ⟨u,G₀,J,pre,co,dis,showing⟩
  | @merge o c d S T P Q G H l r _ z x y =>
    have a := l.kept h odd
    have b := r.kept h odd
    have m := a.clean.build
    obtain ⟨u,v⟩ := fit.join m.confined b.clean.build.confined z
    have left : Disjoint J c.zone := dis.mono_right Set.subset_union_left
    have right : Disjoint J d.zone := dis.mono_right Set.subset_union_right
    rcases mem_union.mp e with w|w
    · exact x u pre co left showing w
    have t := (a.observe (π':=π) (s':=χ) (fun i _ => ⟨rfl,rfl⟩) u pre co left showing).2
    exact y v (pre.chain m.operator) (co.join m.confined) (Set.disjoint_union_left.mpr ⟨right,z⟩) t w

theorem Locked.logged (a : Locked κ θ π χ Γ slot time cards o c d univ τ Q A₀)
    (q : Silent μ θ π χ Γ start time cards 0 a₁ univ Q' A₁)
    (h : Freeze Γ time cards π π₁ ρ) (odd : ∀ i, χ i % 2 = 1)
    (fit : FitsInside d.full A₀ (Spin.physical H)) :
    Logged a.ledger θ π Γ (fun g => (cards g).operator) (fun g => (cards g).core)
      μ start H := by
  intro g
  have b := q.fits h odd (fun g w => a.fits odd fit w)
  obtain ⟨u,G,J,g₀,y,w,v⟩ := q.focus h odd b
    (fun x => ⟨x,fun _ => rfl⟩) (confined_id _ ∅) (Set.empty_disjoint _) μ.first (mem_univ g)
  have t := a.fits odd fit (mem_univ g)
  obtain ⟨P,U,Z,f,s,m,pos,pin,al,leg,off,cross,sm,half,all,k,e,j⟩ := u
  rw [j] at t
  have c := Upper.Build.down t m.clean.build cross
  have x := (m.observe (π':=π) (s':=χ) (fun _ _ => ⟨rfl,rfl⟩) c g₀ y w v).1
  refine ⟨true,P,U,Z,f,s,x.taped,leg,al,isolated pin off sm,j,e,?_⟩
  change Realizes _ _ (cards g).core _
  rw [e]
  exact all 1 (by norm_num)

end NR53.Wedge.Spin.Deferred.Nested
