import NR15.Flag.RibbonAxis

/-! Concatenate disjoint aligned pivot ranges. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs
open NR15.Root.Tags NR15.Tier.Tree
open scoped Classical
variable {F : Type} [Field F] {N : ℕ}
  {p s : Fin N → ℤ} {h : Fin N → Pile F}
  {U H : Type} {D : Skew.Family F (Fin N) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin N)}
  {L : Type} [DecidableEq L]
  {z : Layer R p s h P} {q : z.Tops → Tagged F (Fin N) L}
  {k : H} {T : Set H} {i : Fin N}


open NR15.Root Submodule
variable {K : Type} {τ : Reprice.Task K N}
    {A : Matrix (Fin N) (Fin N) F} {f : L → K} {pay : L → ℤ}
    {Q : H → Tagged F (Fin N) L}


open NR53.Phys.Bands NR15.Tier
variable {M : Fold.Panel F} {m : ℕ} {Y : Publication F N L}
  {x : Cabinet F} {g : ℕ} {j : Fin N} [DecidableEq F]


namespace Pale
open TF
variable {V : Type} [AddCommGroup V] [Module F V]
    {B : Wedge.Form F V} {E : ℕ → (Fin N → F) →ₗ[F] V}
    {d₀ : Ledger F N L} {W : Fin d₀.n → V} {p₀ : ℤ}
    {a : Fold.Slot x} {b₀ : Level.Sound N x}
    (o : Level.Own x N) (sum : ∀ i : Fin N, Pile.Sums i.val (x.2 i.val))
    (u : Release x A τ f pay Y g T z q)
    (start : Fold.top a ≤ g) (stop : g < Fold.bot a) (here : R.hub k = Fold.hub b₀ a)
    {b : ↥(TF.Children z k)} (stays : z.hubs.hub b.val = R.hub k)
    (pass : E g = (E (g+1)).comp (Shadow.back z))
    (free : ∀ j, d₀.column j (R.hub k) = 0)


open Fold.Wave
variable {t : ℕ}


namespace Travel

theorem link {l : ℕ}
    (a : Travel x s E g l j i) (b : Travel x s E l t j i) :
    Travel x s E g t j i := by
  have c : shear x g t i = shear x g l i + shear x l t i := by
    simp only [shear,flow]; ring
  refine ⟨b.rise.trans a.rise,?_,fun h => (b.rate h).trans (a.rate h),?_,?_,
    a.hub.trans b.hub,?_⟩
  · intro h
    rcases lt_or_ge g l with h₁|h₁
    · exact b.rise.trans_lt (a.strict h₁)
    exact (b.strict (h₁.trans_lt h)).trans_le a.rise
  · intro h; rw [c,a.clean h,b.clean h,add_zero]
  · intro h
    by_cases e : shear x l t i = 0
    · rw [c,e,add_zero] at h
      obtain ⟨l,r⟩ := a.fair h
      have q := b.rate (fun t => h (a.clean t))
      have := b.rise
      exact ⟨l,by omega⟩
    exact b.fair e
  rw [a.base,b.base,b.hub,c,add_smul]
  abel

variable (walk : Walk x A τ f pay s Y B E)
include o sum walk

theorem block (hd : g ≤ t) (alive : ∀ l, g ≤ l → l < t →
      j ∈ Level.cell x l j ∧ l < Level.depth x j.val ∧ i ∈ Level.cell x l j) :
    Travel x s E g t j i := by
  induction t, hd using Nat.le_induction with
  | base => exact refl .. 
  | succ d h ih =>
    obtain ⟨a,t₀,m⟩ := alive d h (Nat.lt_succ_self _)
    obtain ⟨U,H,hU,D,R,p,h₁,P,T,z,q,u,y,_⟩ := walk.step d ⟨_,t₀⟩
    have j₀ := u.same a
    apply (ih (fun l b c => alive _ b (Nat.lt_succ_of_lt c))).link
    have f : d < Level.depth x (R.hub (R.ofAxis j)).val := by rw [j₀]; exact t₀
    have n : i ∈ Level.cell x d (R.hub (R.ofAxis j)) := by rw [j₀]; exact m
    have b := step o sum u y f n
    rw [j₀] at b
    exact b

theorem part (h : Fold.top a ≤ t) (l : t ≤ Fold.bot a)
    (m : ∀ d, Fold.top a ≤ d → d < t → i ∈ Level.cell x d (Fold.hub b₀ a)) :
    Travel x s E (Fold.top a) t (Fold.hub b₀ a) i := by
  apply block o sum walk h
  intro d z y
  exact ⟨Fold.resident b₀ (Fold.wide z (y.le.trans l)),
    (Fold.resident b₀ (Fold.wide (Nat.le_succ_of_le z) (Nat.le_trans y l))).1,m d z y⟩

theorem body (m : i ∈ Fold.Core b₀ a) :
    Travel x s E (Fold.top a) (Fold.bot a) (Fold.hub b₀ a) i :=
  part o sum walk (Fold.depth b₀ a) le_rfl (fun _ h t => Fold.persists m h t.le)

theorem side (m : i ∈ Level.cell x (Fold.top a) (Fold.hub b₀ a))
    (l : i ∉ Level.cell x (Fold.bot a) (Fold.hub b₀ a)) :
    Travel x s E (Fold.top a) (Fold.gate b₀ a i) (Fold.hub b₀ a) i := by
  obtain ⟨d,e⟩ := Fold.limits (mem_sdiff.mpr ⟨Fold.in_body.mpr m,mt Fold.in_core.mp l⟩)
  exact part o sum walk d.le e fun _ h t => (Fold.gate_iff h (t.le.trans e)).mpr t

end Travel
end Pale
end NR15.Flag.Ordered

