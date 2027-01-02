import NR15.Flag.PaletteReal
import NR15.Flag.SlotWhole
import NR15.Flag.DeckFinish
import NR15.Flag.RawCost

/-! Physical occurrence, cached packet and label pointers for one
entry. Its identifier bound can be enlarged while preserving all
label pointers below it. -/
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
  {m : ℕ}
  {z : Layer R p s h P} {q : z.Tops → Tagged F (Fin N) (Fin m)}
  {k : H} {T : Set H} {i : Fin N}


open NR15.Root Submodule
variable {K : Type} {τ : Reprice.Task K N}
    {A : Matrix (Fin N) (Fin N) F} {f : (Fin m) → K} {pay : (Fin m) → ℤ}
    {Q : H → Tagged F (Fin N) (Fin m)}


open NR53.Phys.Bands
variable {x : Cabinet F} {g t : ℕ} {j : Fin N}



open NR53.Packing NR15.Tier NR15.Run
variable [DecidableEq F] {M : Fold.Panel F} {y : Publication F N (Fin m)}
    {d : Ledger F N (Fin m)} (r : Profile M x τ f)



variable {a : Fold.Slot x} {b₀ : Level.Sound N x}
open NR15.Tier

abbrev Card := Bundle.Packet × Mem ℕ

structure Manifest (x : Cabinet F) (y : Publication F N (Fin m)) (s : Fin N → ℤ)
    (g : ℕ) (i : Fin N) (d : Ledger F N (Fin m)) (u : Card)
    (Z : TagTree.Array) (n k : ℕ) (θ : d.Slot → Fin N) : Prop where
  valid : AtCell x y s g i d
  stores : Bundle.Resides d u.1 Fin.val Z n k
  pos : Positioned x g i d u.2 θ

def Available (x : Cabinet F) (y : Publication F N (Fin m)) (s : Fin N → ℤ)
    (g : ℕ) (i : Fin N) (u : Card) (Z : TagTree.Array) (n k : ℕ) :=
  ∃ d : Ledger F N (Fin m), ∃ θ, Manifest x y s g i d u Z n k θ

variable {Z Z' : TagTree.Array} {n n' v v' : ℕ} {u : Card} {θ : d.Slot → Fin N}

theorem Manifest.grow (h : Manifest x y s g i d u Z n v θ)
    (l : TagTree.Agrees Z Z' n) (a : n ≤ n') (b : v ≤ v') :
    Manifest x y s g i d u Z' n' v' θ :=
  ⟨h.valid,h.stores.grow l a b,h.pos⟩

theorem Available.grow (h : Available x y s g i u Z n v)
    (l : TagTree.Agrees Z Z' n) (a : n ≤ n') (b : v ≤ v') :
    Available x y s g i u Z' n' v' := by
  obtain ⟨d,θ,m⟩ := h
  exact ⟨_,_,m.grow l a b⟩

def Paint (x : Cabinet F) (s : Fin N → ℤ) :=
  ∀ j : Fin N, s j = TF.tone (decide (j.val < Level.count x))

theorem Paint.white (h : Paint x s) (i : Fin N) (u : Level.count x ≤ i.val) : s i = -1 := by
  simp [h i,TF.tone,Nat.not_lt.mpr u]

theorem Paint.binary (h : Paint x s) (i) : s i = 1 ∨ s i = -1 := by
  rw [h i,TF.tone]; split <;> simp

def Identifies (_M : Fold.Panel F) (Z : TagTree.Array) (N : ℕ) :=
  ∀ i < N, Z i = TagTree.leaf i

theorem Identifies.grow (w : Identifies M Z N) (g : TagTree.Agrees Z Z' n)
    (b : N ≤ n) : Identifies M Z' N :=
  fun i u => (g i (u.trans_le b)).trans (w i u)

end NR15.Flag.Ordered
