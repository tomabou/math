import NR15.Root.MdCup
import NR53.LeafOrder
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

def Node (κ : Archive F (Fin n)) (o : ℕ) (c : Upper (Fin n)) (θ : Fin n → Fin n)
    (π τ χ : Fin n → ℤ) (l : ℤ) (Q : FamilyOut F (Fin n)) (A₀ : Op) :=
  ∃ (p : Fin n → ℤ) (j : Fin n) (P : FamilyOut F (Fin n)) (G : Op)
    (A : Form F (Fin n → F)) (v : Fin n → F) (h : v j = 1),
      Upper.Kept κ.Known true o c θ π p χ P G ∧
      0 < l ∧ j ∈ c.zone ∧ Allowed p χ j v ∧ Legal p χ A ∧
      (∀ i ∉ c.zone, A.val (axis F i) = 0) ∧
      (∀ i k, c.full.together i k → A.val (axis F i) (axis F k) = 0) ∧
      (∀ i ∉ c.zone, v i = 0) ∧
      (∀ i, v i ≠ 0 → p i - p j < 2*l) ∧
      (∀ m : ℤ, 0 < m → Realizes (stretch p j m) χ
        (installed P p A j v) (stars F j c.zone)) ∧
      κ.Known (o+c.nodes) c.zone π p χ l j v (G.trans (liftAt A j v h)) ∧
      (∀ i ∈ c.zone, τ i = stretch p j l i) ∧
      Q = installed P p A j v ∧ A₀ = G.trans (liftAt A j v h)

theorem Node.change (v : Node κ o c θ π τ χ l Q A₀)
    (old : ∀ i, χ i % 2 = 1) (f : ∀ i, χ₂ i % 2 = 1) (b : ∀ i ∈ c.zone,
      π i = π₁ i ∧ τ i = p₂ i ∧ χ i = χ₂ i ∧ θ i = ρ i) :
    Node κ o c ρ π₁ p₂ χ₂ l Q A₀ := by
  obtain ⟨p,j,P,G,A,x,h,u,pos,pin,al,leg,off,cross,sm,half,all,t,e,rfl,rfl⟩ := v
  have m : Upper.Kept κ.Known true o c ρ π₁ p χ₂ P G :=
    .adjust u old (fun i a => ⟨(b i a).1,rfl,(b i a).2.2⟩)
  have allow : Allowed p χ₂ j x := by
    intro i n
    have y : i ∈ c.zone := by_contradiction (fun a => n (sm i a))
    rw [← (b _ pin).2.2.1,← (b _ y).2.2.1]
    exact al i n
  have legal : Legal p χ₂ A := by
    intro i k n
    have i₀ : i ∈ c.zone := by
      by_contra c
      exact n (by rw [off _ c,LinearMap.zero_apply])
    have k₀ : k ∈ c.zone := by
      by_contra c
      exact n (by rw [A.skew,off _ c,LinearMap.zero_apply,neg_zero])
    rw [← (b _ i₀).2.2.1,← (b _ k₀).2.2.1]
    exact leg _ _ n
  refine ⟨p,j,P,G,A,x,h,m,pos,pin,allow,legal,off,cross,sm,half,?_,?_,?_,rfl,rfl⟩
  · intro z d
    refine installed_valid f legal allow m.clean.build.good.sound ?_ d
    have c := (all z d).span
    rw [installed,transfer_set,← Submodule.map_span] at c
    exact c
  · exact ⟨t.valid,t.area,t.time,t.base,t.pin,t.row⟩
  intro i a
  exact (b i a).2.1.symm.trans (e _ a)

theorem peak (o₁ : ∀ i, χ i % 2 = 1) (w : Upper.Kept κ.Known true o (.rise l c) θ π τ χ Q A₀) :
    Node κ o c θ π τ χ l Q A₀ := by
  generalize h : Upper.rise l c = d at w
  induction w with
  | real | merge | cut => contradiction
  | @raise o a θ π p s Q G l₀ j v k A b pos held allow legal off cross sm u₀ z m ih =>
    cases h
    exact ⟨p,j,Q,G,A,v,k,b,pos,held,allow,legal,off,cross,sm,u₀ rfl,z,m,
      fun _ _ => rfl,rfl,rfl⟩
  | adjust _ f b ih =>
    cases h
    exact (ih f rfl).change f o₁ b

theorem fork (w : Upper.Kept κ.Known true o (.merge c d) θ π τ χ Q A₀) :
    ∃ P R G H, Upper.Kept κ.Known true o c θ π τ χ P G ∧
      Upper.Kept κ.Known true (o+c.nodes) d θ π τ χ R H ∧
      Disjoint c.zone d.zone ∧ Q = combine P R ∧ A₀ = G.trans H := by
  generalize h : Upper.merge c d = z at w
  induction w with
  | real | raise | cut => contradiction
  | merge a b m _ _ => cases h;exact ⟨_,_,_,_,a,b,m,rfl,rfl⟩
  | adjust _ f b ih =>
    cases h
    obtain ⟨P,R,G,H,g,t,d,rfl,rfl⟩ := ih rfl
    exact ⟨_,_,_,_,.adjust g f (fun i a => b i (.inl a)),
      .adjust t f (fun i a => b i (.inr a)),d,rfl,rfl⟩

theorem germ (w : Upper.Kept κ.Known true o (.real β) θ π τ χ Q A₀) :
    Spin.Kept κ.Known true o β π τ χ Q A₀ := by
  generalize h : Upper.real β = z at w
  induction w with
  | merge | raise | cut => contradiction
  | real q => cases h;exact q
  | adjust _ f b ih =>
    cases h
    exact .adjust (ih rfl) f (fun i a => ⟨(b i a).1,(b i a).2.1,(b i a).2.2.1⟩)

end NR53.Wedge.Spin.Deferred.Nested
