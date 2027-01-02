import NR15.Flag.FoamSeats
import NR15.Flag.HarborPale
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Foam
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR15.Run
open NR15.Root.DNS Finset Module NR15.Flag.Numerical NR15.Flag.Ordered
open NR15.Tier
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {N K J m n t i j k l h r o L S R : ℕ}
    {x : Cabinet F} {p : Level.Sound N x} {q : Fold.Slot x}
    {s : Fin N → ℤ} {uid : Fin N → ℕ} {ξ : Mem ℕ}
    {D : Finset (Fin N)} {A : Ids} {d : Bool}
    {ι : Type} {T : ι → ℝ}

variable {U : Fin N → Fin N → F}
    {d₀ : Mix.Shelf} {V : Mix.Reg F N}
    {E : Pullback F N}

def lines (s : Fin N → ℤ) (ξ : Mem ℕ) (D : Finset (Fin N))
    (U : Fin N → Fin N → F) : Mix.Reg F N :=
  fun c j v => ∃ i ∈ D, ξ i.val = j ∧ Beam.want s c i ∧ U i = v

structure Exactly (p : Level.Sound N x) (q : Fold.Slot x)
    (H : Mix.Reg F N) (a : Mix.Shelf) : Prop where
  records : Mix.Records a H
  small : ∀ d, (Mix.get a d).1+1 ≤ 6*Ridge.piece p q d

theorem present (v : Fold.Names A D) (w : Paint x s) (U : Fin N → Fin N → F)
    (ξ : Mem ℕ) :
    Mix.Records (seats ξ (Level.count x) A) (lines s ξ D U) := by
  intro c j
  rw [Mix.member,seats,Mix.get_rekey,Mix.applyIds_mem (colour v (mask w) c)
    (uid:=fun i => ξ i.val) (fun i _ => rfl)]
  constructor
  · rintro ⟨i,h,rfl⟩
    obtain ⟨y,m⟩ := mem_filter.mp h
    exact ⟨_,i,y,rfl,m,rfl⟩
  rintro ⟨_,i,h,rfl,m,rfl⟩
  exact ⟨i,mem_filter.mpr ⟨h,m⟩,rfl⟩

theorem small (v : Fold.Names A D) (w : Paint x s) (h : D ⊆ Fold.Light p q)
    (ξ : Mem ℕ) (d : Bool) :
    (Mix.get (seats ξ (Level.count x) A) d).1 ≤ Ridge.piece p q d := by
  rw [exact_size v w]
  refine le_trans ?_ (Nat.le_add_right _ _)
  cases d
  · exact card_le_card h
  exact card_le_card (filter_subset_filter _ h)

theorem join (v : Fold.Names A D) (w : Paint x s) (h : D ⊆ Fold.Light p q)
    (ξ : Mem ℕ) (U : Fin N → Fin N → F)
    (y : Mix.Records d₀ V) (c : ∀ d, (Mix.get d₀ d).1 ≤ Ridge.piece p q d) :
    Exactly p q (lines s ξ D U ⊔ V)
      (Mix.union (seats ξ (Level.count x) A) d₀) := by
  refine ⟨(present v w U ξ).union y,?_⟩
  intro d
  rw [Mix.at_union]
  have f := Mix.together_size.trans (Nat.add_le_add (small v w h ξ d) (c d))
  have g : 2 ≤ Ridge.piece p q d := Nat.le_add_left _ _
  omega

theorem white (v : Fold.Names A (Fold.Body p q \ Fold.Core p q)) (w : Paint x s)
    (E : Pullback F N) (ξ : Mem ℕ) :
    Exactly p q (Flood.fringeRows x p q s E ξ) (seats ξ (Level.count x) A) := by
  refine ⟨present v w (fun i => E (Fold.gate p q i) (NR53.Skew.axis F i)) ξ,?_⟩
  intro d
  have f := small v w (p:=p) (q:=q) (fun _ h => by
    obtain ⟨u,e⟩ := mem_sdiff.mp h
    exact mem_filter.mpr ⟨u,fun _ m y => e (m.1.2 y)⟩) ξ d
  have g : 2 ≤ Ridge.piece p q d := Nat.le_add_left _ _
  omega

end NR15.Flag.Aux.Foam
