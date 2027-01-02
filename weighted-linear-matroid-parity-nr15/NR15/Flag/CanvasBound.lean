import NR15.Flag.CanvasRate
import NR15.Flag.ClothModel
import NR15.Flag.ClothUse
import NR15.Flag.MixStorage

/-! Local witnesses for the actual emitted frames. Translating a
subinterval to its chronological origin needs no new size estimates. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Station.Menu
open NR53 NR15.Run NR15.Root.DNS NR15.Flag.Numerical Finset Module
open NR15.Flag.Ordered Bundle Crossing Weave Sluice
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {N : ℕ}
    {i j k l n m o p t h K L u M : ℕ} {δ : ℝ}
    {ι : Type} {T : ι → ℝ}
    {s : Fin N → ℤ} {uid : Fin N → ℕ}
    {c back : Bool}

variable {A : ℕ → Node F N} {D : ℕ → Stroke F N}
    {B C : Node F N} {e : Stroke F N} 
    {x : Lace.Source F} {z : Script F} {W : Mem (Page F)}


variable {d : Issue F} {a b : Mix.Shelf} {G : Grid F}
    {Q : Mix.Reg F N} {U : Set ℕ}
local notation "cut₀" => (Prod.fst (Prod.fst d))
local notation "start₀" => (Prod.fst (Prod.snd cut₀))
local notation "len₀" => (Prod.snd (Prod.snd cut₀))
local notation "table₀" => (Prod.fst cut₀)
local notation "test₀" => (((deck d,a),b),G)
local notation "public₀" => (Mix.call test₀ c)
local notation "chart₀" => (Node.chart ∘ A)
local notation "list₀" => (Node.list ∘ A)
local notation "arms₀" => (Node.arms ∘ A)
local notation "base₀" => (Node.base ∘ A)
local notation "open₀" => (Stroke.start ∘ D)
local notation "pin₀" => (Stroke.pivot ∘ D)
local notation "data₀" => (Stroke.entry ∘ D)
local notation "tape₀" => (Lace.events data₀)
local notation "fill₀" => (Beam.fill open₀ (Node.chart (A n)) n)
local notation "height₀" => (Prod.fst (Prod.snd d))
local notation "last₀" => (start₀ + len₀)
local notation "cols₀" => (Prod.fst (Mix.get a (!c)))


namespace Cloth
variable {S α β N₀ R h₀ : ℕ} {r₀ : Bool → ℕ}

variable (σ : Scale N₀ R h₀ S L)
    (P : Model N₀ R S α r₀ a)
    (Q₁ : Local S r₀ b)
    (D₁ : Frame S h₀ L r₀ n A D d)
local notation "rate₀" => (bill S len₀ (r₀ false) α β)
local notation "valid₀" => (Weave.limit list₀ c (Station.effort D c) start₀ len₀)

open NR53.Phys.Bands NR53.Front NR15.Tier
variable {X : Cabinet F} {q : Fold.Slot X} {v : Level.Sound N X}
  {J : ℕ} {P₁ : Page F}

structure Costed (v : Level.Sound N X) (q : Fold.Slot X) (J : ℕ)
    (e : Stroke F N) (P : Page F) : Prop where
  price : ∀ c, e.effort c ≤ J*Ridge.piece v q c
  size : ∀ b c f, (select P b c f).1 + 1 ≤ J*Ridge.piece v q c

structure Limits (v : Level.Sound N X) (q : Fold.Slot X) (J : ℕ) (n : ℕ)
    (A : ℕ → Node F N) (D : ℕ → Stroke F N) (W : Mem (Page F)) : Prop where
  depth : n ≤ Ridge.finish v q
  initial : ∀ c, #(Bundle.pool (A 0).list c) ≤ 2*Ridge.rows v q c
  prices : ∀ j < n, ∀ c, (D j).effort c ≤ J*Ridge.allot v q c j
  sizes : ∀ j < n, ∀ b c f, (select (W j) b c f).1 + 1 ≤ J*Ridge.allot v q c j

theorem Costed.rate (h : Costed v q J e P₁)
    {r : Fold.Slot X} (w : Ridge.under v r q) (t : i < Ridge.width q) (c : Bool) :
    e.effort c ≤ J*Ridge.allot v r c (Ridge.start v q+i) := by
  rw [Ridge.located w t]
  exact h.price c

theorem Costed.sum (h : Costed v q J e P₁)
    {r : Fold.Slot X} (w : Ridge.under v r q) (t : i < Ridge.width q) (b c f : Bool) :
    (select P₁ b c f).1 + 1 ≤ J*Ridge.allot v r c (Ridge.start v q+i) := by
  rw [Ridge.located w t]
  exact h.size b c f

variable (e₀ : Limits v q J n A D d.1.1.1.2)
    (p₀ : Sequence s uid n A D)
    (x₀ : 36*J+12 ≤ S)
    (t₀ : d.1.1.2.1+d.1.1.2.2 ≤ n)
include e₀
theorem Limits.spend (g : o+i ≤ n) :
    (∑ j ∈ range i, Station.effort D c (o+j)) ≤ 18*J*Ridge.rows v q c :=
  Ridge.allowance (g.trans e₀.depth)
    (fun j u => e₀.prices _ ((Nat.add_lt_add_left u o).trans_le g) c)

theorem Limits.atStart (g : i ≤ n) :
    Weave.limit list₀ c (Station.effort D c) 0 i ≤ (18*J+2)*Ridge.rows v q c := by
  rw [Nat.add_mul]
  rw [Nat.add_comm (18*J*_)]
  exact Nat.add_le_add (e₀.initial c) (e₀.spend (by simpa using g : 0+i ≤ n))

include t₀ in
theorem Limits.bill :
    effort (script d c) ≤ 18*J*Ridge.rows v q c := by
  let f (j : ℕ) := (names (script d c) j).1 + 1
  have y : ∀ j < len₀, f j ≤ J*Ridge.allot v q c (start₀+j) := by
    intro j h
    unfold f
    rw [(requested (a:=d.1.2) (b:=d.1.2) (G:=fun _ _ => 0) d c).page h]
    exact e₀.sizes _ ((Nat.add_lt_add_left h _).trans_le t₀) _ _ _
  exact Ridge.allowance (t₀.trans e₀.depth) y

include p₀ t₀ in
theorem Limits.charge :
    Weave.limit list₀ c (Station.effort D c) start₀ len₀ ≤ (36*J+2)*Ridge.rows v q c := by
  have l : start₀ ≤ n := (Nat.le_add_right _ _).trans t₀
  have a₁ : Bundle.pool (list₀ start₀) c ⊆ saved list₀ c start₀ := saved_at le_rfl
  have e := ((card_le_card a₁).trans ((p₀.flags c).size l)).trans (e₀.atStart l)
  refine (Nat.add_le_add e (e₀.spend t₀)).trans_eq ?_
  ring

end Cloth
end NR15.Flag.Aux.Station.Menu

