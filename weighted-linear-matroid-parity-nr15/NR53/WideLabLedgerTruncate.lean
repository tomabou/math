import NR53.WideLabLedgerCard
import NR53.WideLabGather
import NR53.WideLabLedgerDisplay

/-! At each node prove the graded semantics and the actual selected support for the very same lower operator. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Crop
open Matrix Finset Module Skew
open scoped Classical
variable {F I J : Type} [Field F]
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] {e : J ↪ I}
  {i j k : J} {a b : I} {L : Set I} {M : Set J} {r : Bool} {w d l : ℤ}
  {p s π u t q : I → ℤ} {v : I → F} {h : v (e j) = 1}
  {H A K : Form F (I → F)} {P₀ P₁ : FamilyOut F I} {Q₀ Q₁ : FamilyOut F J}
  {B B' : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
  {G G' : Ext F (J → F) ≃ₗ[F] Ext F (J → F)}
  {α β : Structure I} {α' β' : Structure J}
  {x y : Ext F (I → F)} {z z' : Ext F (J → F)}
  {κ : Archive F I} {φ : Archive F J} {o m : ℕ}
local notation "V" => I → F
local notation "W" => J → F
local notation "D" => Ext F (I → F)
local notation "E" => Ext F (J → F)
open Deferred Wedge.Recover
variable {V₀ R₀ : Type} [Fintype V₀] [DecidableEq V₀] [DecidableEq R₀]
  {τ : I → R₀ → Prop} {Θ : V₀ → Tagged F I R₀} {j₀ : V₀}
  {S₀ : Set V₀} {J₀ : Finset R₀} {X : List I} {Y : List J} {Δ : Set I}

section

structure Surface (τ : I → R₀ → Prop) (Θ : V₀ → Tagged F I R₀) (S₀ : Set V₀)
    (α : Structure I) (Ω : Set I) (π σ p s : I → ℤ) (γ ξ : ℤ)
    (Q : FamilyOut F I) (A₀ A₁ : D ≃ₗ[F] D) : Prop where
  semantics : Ready α Ω π σ p s γ ξ Q A₁
  selected : Panel τ Θ S₀ α Ω π σ p s γ ξ Q A₀ A₁

variable {Ω Ω' : Set I} {σ π' σ' p' s' : I → ℤ}
  {γ ξ γ' ξ' : ℤ} {S₁ : Set V₀} {c : V}

theorem Surface.ground (u : Built r α π p s P₀ B) (o : ∀ i, s i % 2 = 1) :
    Surface τ Θ ∅ α ∅ π s p s 0 0 P₀ B B :=
  ⟨Ready.ground u o,Panel.ground u o⟩

theorem Surface.adjust (h : Surface τ Θ S₀ α Ω π σ p s γ ξ P₀ B B')
    (o : ∀ i, σ i % 2 = 1) (u : ∀ i, s i % 2 = 1)
    (v : ∀ i ∈ α.zone, π i = π' i ∧ σ i = σ' i ∧ p i = p' i ∧ s i = s' i) :
    Surface τ Θ S₀ α Ω π' σ' p' s' γ ξ P₀ B B' :=
  ⟨h.semantics.adjust o u v,h.selected.adjust o u v⟩

theorem Surface.join {C C' : D ≃ₗ[F] D}
    (h : Surface τ Θ S₀ α Ω π σ p s γ ξ P₀ B B')
    (k : Surface τ Θ S₁ β Ω' π σ p s γ' ξ' P₁ C C')
    (d : Disjoint S₀ S₁) (f : Disjoint α.zone β.zone)
    (o : ∀ i, σ i % 2 = 1) (u : ∀ i, s i % 2 = 1) :
    Surface τ Θ (S₀ ∪ S₁) (.merge α β) (Ω ∪ Ω') π σ p s (γ+γ') (ξ+ξ')
      (combine P₀ P₁) (B.trans C) (B'.trans C') :=
  ⟨h.semantics.join k.semantics f o u,h.selected.join k.selected d f o u⟩

theorem Surface.rise {k : v a = 1}
    (h : Surface τ Θ S₀ α Ω π σ p s γ ξ P₀ B B')
    (o : ∀ i, σ i % 2 = 1) (u : ∀ i, s i % 2 = 1)
    (y : 0 < l) (mem : a ∈ α.zone) (g : Legal p s A) (t : Allowed p s a v)
    (away : Confined (liftAt A a v k) α.zone)
    (q : Realizes (stretch p a l) s (installed P₀ p A a v) (stars F a α.zone)) :
    Surface τ Θ S₀ (.stretchBy l α) Ω π σ (stretch p a l) s γ ξ
      (installed P₀ p A a v) (B.trans (liftAt A a v k)) (B'.trans (liftAt A a v k)) :=
  ⟨h.semantics.raise o u y mem g t away q,h.selected.high o u y mem g t away q⟩

end

/-! Leaf displays only read prices and signs on their own domain. -/
theorem leaf_change (h : a ∈ L) {π' σ : I → ℤ}
    (p₀ : ∀ i ∈ L, p i = π' i) (s₀ : ∀ i ∈ L, s i = σ i) :
    leaf F p s a L = leaf F π' σ a L := by
  funext w d x y
  apply propext
  unfold leaf
  rw [p₀ a h,s₀ a h]
  apply or_congr_right
  apply exists_congr
  intro i
  apply and_congr_right
  intro q
  rw [p₀ i q,s₀ i q]

/-! Restrict an entire original card to the current axes and return both the source and exposed certificates. -/
section

structure Socket (τ : J → R₀ → Prop) (Θ : V₀ → Tagged F J R₀) (j₀ : V₀)
    (α : Structure J) (π p s : J → ℤ) (a b : J)
    (G T : E ≃ₗ[F] E) : Prop where
  spin : Spin G
  confined : Confined G α.zone
  all : ∀ l : ℤ, 0 < l →
    Surface τ Θ {j₀} (.stretchBy l α) α.zone π s
      (stretch (edge a b p) b l) (edge a b s) (gap a b p) (gap a b s)
      (leaf F (stretch (edge a b p) b l) (edge a b s) b α.zone)
      (LinearEquiv.refl F E) (G.trans T)

variable {T : Tagged F I R₀} {D₀ D₁ : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
  {E₀ E₁ : Ext F (J → F) ≃ₗ[F] Ext F (J → F)}

set_option maxHeartbeats 1550000 in
theorem Card.truncate
    (c : Card τ T L (e i) π p s α B)
    (u : L ⊆ Set.range e) (o : ∀ i, s i % 2 = 1)
    (t : Tracks e D₀ E₀) (t' : Tracks e D₁ E₁)
    (m : Held (e ⁻¹' L) (p ∘ e) (s ∘ e) i j E₀ E₁)
    (z : Θ j₀ = fun J => send (T J) p s (e i) (e j) D₀ D₁) :
    ∃ α' G, Crop.Frame e α α' ∧ Tracks e B G ∧
      Socket (τ ∘ e) (takeTags e Θ) j₀ α' (π ∘ e) (p ∘ e) (s ∘ e) i j G E₀ := by
  obtain ⟨rfl,P,A₀,Z,v,pin,h,g,a,off,small,rfl,r,source⟩ := c
  have place : Located (installed P p Z (e i) v) α.zone := by
    rintro w b _ _ ⟨x,y,v',rfl,_⟩
    exact (isolated (h:=pin) m.initial off small).inside (Set.Subset.refl _) (h.good.located v')
  obtain ⟨β,Q,H₀,f,b,rel,w⟩ := restrict_display h u o
  have o' : ∀ i, (s ∘ e) i % 2 = 1 := fun i => o (e i)
  have tr := w.chain (travel e Z i v pin)
  have n := rel.raise u o g a b.good.sound (show (0:ℤ) < 1 by decide) r
  have u' : Allowed (p ∘ e) (s ∘ e) i (v ∘ e) := fun i k => a (e i) k
  have n' := n
  rw [f.zone] at n' m
  have alone := isolated (h:=show (v ∘ e) i = 1 from pin) m.initial
    (f.off off) (fun _ q => small _ (f.mem.not.mp q))
  refine ⟨β,_,f,tr,b.operator.chain (lift_spin _ _ _ _),b.confined.thenOp alone,?_⟩
  intro l d
  refine ⟨m.unfold_branch o' d b (legal e g) u' alone n',
    Panel.cut m o' d b (legal e g) u' alone n' ?_⟩
  rintro J _ _ ⟨x,y,k,rfl,rfl⟩ nz
  rw [z] at k
  obtain ⟨q,_,z⟩ := source _ _ _ _ _ _ k (fun r => nz (by rw [r,map_zero]))
  have word := transfer_origin u (tr.chain t) z
  rw [f.zone] at word
  exact ⟨transfer_send u r n place (rel.next p Z i v) t t' q nz,word⟩

end

end NR53.Wedge.Spin.Crop
