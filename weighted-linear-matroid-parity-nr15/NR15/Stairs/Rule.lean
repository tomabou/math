import NR15.Stairs.Birth
import NR15.Blank.Bound
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Stairs


open NR53 NR15.Tenure
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n p k i j u v x y s t l r : ℕ}
  {c e : Mem ℕ}

open NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested
open NR53.Wedge.Spin.Deferred.Ledger NR53.Wedge.Spin.Deferred.Nested.Cycle
open NR53.Wedge.Recover NR53.Branched NR53.Branched.UpperFile
open NR15.Root NR15.Root.Cargo NR15.Flag.Lobby
variable [NeZero n] {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {h : Pitch} {g f z y₀ : Part F n} {φ ψ : Fin n ≃ Fin n}
  {a b d : Fin n → Fin n → Prop}
  {P : Parent F I n k a} {Q : Parent F I n k b} {R : Parent F I n k d}

open NR15.Root.Mid NR15.Root.Pivot NR53.Wedge.Spin.Deferred.Nested.Cut.Chime
variable {k₀ : ℕ} {O : Parent F J n k₀ a}
  {base : I → ℕ} {stub : TagBase F} {active : Mem Bool} {flags : Mem ℕ}
  {book₀ : Binder F} {D₀ : J → Act F n} {m : ℕ} {old hot cold : Part F n}

variable {deck deck' : Deck F} {m₀ : Maps}

open NR53.Wedge.Spin.Deferred.Nested.Cut
variable {M : Set (Fin n)} {δ : Fin n → Bool} {c₀ d₀ : Upper (Fin n)}
  {U : Finset ℕ} {ρ : Fin n → Fin n} {μ : Replace.Packet F}

def Rule (h : Pitch) (i : ℕ) (δ : Fin n → Bool) (M L : Set (Fin n)) :=
  Cut.big (Slice.sort h.N h.H (h.near i)) δ L ∧
    (Cut.big (Slice.sort h.N h.H (h.far i)) δ L ∨ ∃ j ∈ L, j ∈ M)

theorem Rule.up : Upward (Rule h i δ M) := by
  rintro L S p ⟨u,v|⟨j,w,z⟩⟩
  · exact ⟨upward _ _ p u,.inl (upward _ _ p v)⟩
  exact ⟨upward _ _ p u,.inr ⟨j,p w,z⟩⟩

theorem big_of_le {L : Set (Fin n)} {N H : ℕ} (y : x ≤ k)
    (q : Cut.big (Slice.sort N H k) δ L) : Cut.big (Slice.sort N H x) δ L :=
  ⟨lt_of_le_of_lt (Nat.mul_le_mul_left N y) q.1,q.2⟩

theorem Rule.big (y : i ≤ h.d) (L : Set (Fin n))
    (q : Cut.big (Slice.sort h.N h.H (h.far i)) δ L) :
    Rule h i δ M L :=
  ⟨big_of_le (by have := h.sizes y;omega) q,.inl q⟩

theorem Rule.deep (v : Deep (Cut.big (Slice.sort h.N h.H (h.near (i+1)-2)) δ) d₀) :
    Deep (Rule h i δ d₀.hidden) d₀ := by
  intro l α x
  have q := v x
  obtain ⟨j,y,_⟩ := q.2
  exact ⟨big_of_le (by unfold Pitch.near;omega) q,.inr ⟨j,y,x.below y⟩⟩

theorem held_of_choice
    (q : Choice (Rule h i δ M) (h.height i,1) 0 c₀ d₀ U) :
    Weave.Anchored h.N h.H (h.near i-2) c₀ ρ δ := by
  intro l α t j _
  have s := (q.space.2 t).1.1
  have u : h.near i = h.near i-2+1+1 := by unfold Pitch.near;omega
  rw [u] at s
  exact Weave.larger s _

theorem fresh_of_choice
    (q : Choice (Rule h i δ M) (h.height i,1) 0 c₀ d₀ U)
    (ok : NR15.Blank.Ok μ δ c₀) (s : c₀.Separate) (hi : i ≤ h.d)
    (hg : g.shape = c₀) (hb : g.bits = δ) (hx : g.chart = μ) :
    FreshCut h i g := by
  constructor <;> rw [hg]
  · rw [hx,hb]
    exact NR15.Blank.fresh_low q ok rfl Rule.up s (Rule.big hi)
  · rw [hx]
    exact NR15.Blank.fresh_margin q ok (fun l α v => by
      obtain ⟨j,t,_⟩ := (q.space.2 v).1.2
      exact ⟨j,t⟩)
  rw [hb]
  exact held_of_choice q


end NR15.Stairs
