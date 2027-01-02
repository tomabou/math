import NR15.Flag.OrderedSpan
import NR15.Flag.OrderedActual

/-! Degree interface of the flat table. Both the frozen coloring and
the price grade satisfy the same equations. -/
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

open Pf.Tag.Setting NR15.Root
namespace TF

variable {I : Type} [Fintype I] [DecidableEq I] [DecidableEq F] [Fintype L]
  {Y : ↥(Children z k) → Type} [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
  {S : I → I} {seed : ∀ i,Y i} {tip : All seed → I} {M : I → Fin N → F}
  {ρ : I → ℕ} {w : NR15.Root.Flag.Sequence I F}
  {groups : ∀ i,Y i → Finset L} {r : ∀ i,Y i → ℕ} {v : ∀ i,Y i → Fin N → F}
  {pay : L → ℤ} {own : z.Tops → Set L}
  (saved : Loaded R s p h P) (odd : ∀ i, s i % 2 = 1)
  (forgetful : (fun i => forget (q i)) = z.parts)
  (snd : Sound (Recover.restore z.split q z.boss P) T R.hub) (m : k ∈ T)
  (old : Sound q (z.boss ⁻¹' T) z.hubs.hub)
  (acct : Account q (z.boss ⁻¹' T) pay own)
  (child : ∀ i, Box (q i.val) (z.hubs.hub i.val) (seed i) (v i) (groups i) (r i))
  (a₀ : Atlas (owner seed) S tip z.hubs.hub (vector seed v) M)
  (paid : ∀ i, ρ (tip i) = priority seed r i)

variable {b : ↥(Children z k)} {j : Fin N}
  (colored : ∀ i a, a ≠ seed i → mono s (v i a))

open Submodule
local notation "E" => grove R k
local notation "f₀" => trial z k
local notation "L₀" => Wedge.extend (F:=F) M
local notation "J₀" => z.L₀.comp (Wedge.extend (F:=F) M)
local notation "K₀" => Wedge.Form.table (contact z) M

variable {t : Fin N → ℤ} {b : ℤ} {u : I → ℤ}

structure Dye (K : Matrix I I F) (f : I → F) (u : I → ℤ) (b : ℤ) : Prop where
  link : ∀ i j, K i j ≠ 0 → u i + u j = 0
  entry : ∀ i, f i ≠ 0 → u i = b

theorem lift_solid {x : I → F} (v : ∀ i, solid t (u i) (M i)) (a : solid u b x) :
    solid t b (L₀ x) := by
  intro j n
  change (∑ i, x i • M i) j ≠ 0 at n
  rw [Finset.sum_apply] at n
  obtain ⟨i,_,g⟩ := exists_ne_zero_of_sum_ne_zero n
  rw [Pi.smul_apply,smul_eq_mul] at g
  exact (v i j (right_ne_zero_of_mul g)).trans (a i (left_ne_zero_of_mul g))

theorem supports {x : Fin N → F} {d : Dual F (Fin N → F)}
    (n : d x ≠ 0) : ∃ i, x i ≠ 0 ∧ d (axis F i) ≠ 0 := by
  have g : x = ∑ j, x j • axis F j := by
    ext j
    exact (embed_at (f:=id) Function.injective_id x j).symm
  rw [g,map_sum] at n
  obtain ⟨i,_,h⟩ := exists_ne_zero_of_sum_ne_zero n
  rw [map_smul,smul_eq_mul] at h
  exact ⟨i,left_ne_zero_of_mul h,right_ne_zero_of_mul h⟩

theorem dye (c : Compatible 0 t (contact z) (contact z))
    (d : Wedge.Priced 0 t 0 (-b) f₀ f₀) (v : ∀ i, solid t (u i) (M i)) :
    Dye K₀ (f₀ ∘ M) u b := by
  constructor
  · intro i j h
    change (contact z).val (M i) (M j) ≠ 0 at h
    obtain ⟨n,hn,a⟩ := supports h
    rw [← LinearMap.flip_apply] at a
    obtain ⟨m,hm,e⟩ := supports a
    rw [← v i m hm,← v j n hn]
    exact ((c m).lower n e).2
  intro i h
  obtain ⟨j,m,e⟩ := supports (d:=f₀) h
  rw [← v i _ m]
  exact (neg_add_eq_zero.mp (d.lower _ e).2).symm

include a₀ in
theorem input_grades (b : ∀ i x, x ≠ seed i → mono t (v i x)) :
    ∃ u : I → ℤ, ∀ i, solid t (u i) (M i) := by
  have ok (i : I) : mono t (M i) := by
    obtain ⟨j,rfl|rfl⟩ := a₀.full i
    · rw [a₀.vector]
      exact b j.1 _ j.2.prop
    rw [a₀.base]
    refine ⟨t (z.hubs.hub (owner seed j)),fun i h => congrArg t (by_contradiction fun n => h ?_)⟩
    simp [axis,n]
  exact Classical.axiomOfChoice ok

end TF
end NR15.Flag.Ordered
