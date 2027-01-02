import NR15.Flag.PaleColors

/-! The effect of the closed formula on both grades is local. -/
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
variable {u n : ℕ} {K : Type} {τ : Reprice.Task K N}
    {A : Matrix (Fin N) (Fin N) F} {f : L → K} {pay : L → ℤ}
    {Q : H → Tagged F (Fin N) L}

open TF
namespace Pale
variable [Fintype U] {d : ↥(TF.Children z k) → Ledger F N L}
    (a : Data A τ f pay R p s h P T)
    (e : ∃ i, (h i).2.1 ≠ 0)
    (c : Calendar A τ f pay s z.hubs (Drain.before R p h) z.pile z.parts (z.boss ⁻¹' T) q)
    (safe : Safe (Recover.restore z.split q z.boss P) T)
    (m : k ∈ T)
    (seen : ∀ i, (d i).Valid (q i.val) (z.hubs.hub i.val) (Drain.before R p h) s)



variable [Fintype L]

variable [DecidableEq F] (valid : ∀ i, (d i).Ranked (q i.val) (z.hubs.hub i.val))



variable {b : ↥(Children z k)} (retain : z.hubs.hub b.val = R.hub k)
    (plain : ∀ t : ↥(Children z k), t ≠ b → ∀ i, z.hubs.ofAxis i = t.val → s i = -1)
    (binary : ∀ i, s i = 1 ∨ s i = -1)

local notation "M" => removeStem F (Hubs.hub R k)
local notation "J" => axis F (Hubs.hub R k)
local notation "f₁" => trial z k
local notation "A₁" => contact z
local notation "origin" => Pale.index (unit d) b

variable {π : ↥(Children z k) → ℕ} (g : Agenda d b π n)

local notation "p₀" => Drain.before R p h
def hue (u : Option (Pair d b)) (j : (d b).Slot) :=
  match u with
  | none => tones d ⟨b,j⟩
  | some _ => -1

def rate (u : Option (Pair d b)) (j : (d b).Slot) :=
  match u with
  | none => wages d ⟨b,j⟩
  | some q => if a₁ q j = 0 then wages d ⟨zoneOf q,none⟩ else wages d (address d q.val)

include a e c safe m seen retain plain
theorem colors_read (u : Option (Pair d b)) (j : (d b).Slot) :
    solid s (hue u j) (top d (origin u j)) ∧
    solid p₀ (rate u j) (top d (origin u j)) := by
  cases u with
  | none =>
    cases j with
    | none =>
      rw [Pale.empty]
      exact ⟨fun _ t => (t rfl).elim,fun _ t => (t rfl).elim⟩
    | some j =>
      rw [Pale.stem a e c safe m seen retain]
      · exact ⟨(seen b).hues j,(seen b).prices j⟩
      simp [unit]
  | some u =>
    have g := single_price seen (origin (some u) j)
    rw [Pale.side a e c safe m seen retain plain] at g ⊢
    have lo₀ : solid s (-1) (lo u) := by
      intro i n
      exact (congrArg s (by_contradiction fun p => n (Pi.single_eq_of_ne p 1))).trans (white plain u)

    have q : solid p₀ (wages d (address d u.val)) (hi u) := by
      rcases u with ⟨⟨j,⟨_|r,t⟩⟩,v⟩
      · exact (t rfl).elim
      exact (seen j).prices r
    refine ⟨?_,color_two (TF.rates seen ⟨zoneOf u,none⟩) q g (branch c seen u)⟩
    intro i t
    by_cases h : lo u i = 0
    · exact leaves c seen plain u i (by_contradiction fun n => t (by simp [twin,h,
        show hi u i = 0 from not_ne_iff.mp n]))
    exact lo₀ i h
end Pale
end NR15.Flag.Ordered
