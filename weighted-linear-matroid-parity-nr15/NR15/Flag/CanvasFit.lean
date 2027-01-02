import NR15.Flag.CanvasBound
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
variable (e₀ : Limits v q J n A D d.1.1.1.2)
    (p₀ : Sequence s uid n A D)
    (x₀ : 36*J+12 ≤ S)
    (t₀ : d.1.1.2.1+d.1.1.2.2 ≤ n)
    (r : ∀ c, (Mix.get d.1.2 c).1 ≤ Ridge.rows v q c)
local notation "rows₀" => (Ridge.rows v q)

include e₀ x₀ r

theorem Limits.local_size (p : Sequence s uid n A D)
    (h : t ≤ n) :
    Local S rows₀ (Mix.owners d.1.2 t list₀) := by
  constructor
  intro c
  refine (Mix.owners_size (p.flags c) h).trans ?_
  refine (Nat.add_le_add (r c) (e₀.atStart h)).trans ?_
  have l := Nat.mul_le_mul_right (rows₀ c) x₀
  rw [Nat.add_mul,Nat.mul_assoc] at l
  rw [Nat.add_mul,Nat.mul_assoc]
  omega

include p₀ t₀
theorem Limits.frame
    (length : 6*(Ridge.finish v q+1) ≤ S*h₀)
    (height : d.2.1 = S*h₀)
    (levels : d.2.2.2+1 ≤ L)
    (pos : ∀ c, 0 < (Mix.get d.1.2 c).1) :
    Frame S h₀ L rows₀ n A D d := by
  have g : len₀ ≤ Ridge.finish v q :=
    (Nat.le_add_left _ _).trans (t₀.trans e₀.depth)
  refine ⟨t₀,(Nat.mul_le_mul_left 6 (Nat.succ_le_succ g)).trans length,
    height,levels,pos,?_,?_,?_⟩
  · intro c
    have h := r c
    have y := (Ridge.regular v q).total
    have k := Ridge.slot_rows v q c
    have p := Ridge.rows_pos v q c
    have m := Nat.mul_le_mul_right (rows₀ c) (show 12 ≤ S by omega)
    unfold Ridge.finish at g
    omega
  · intro c
    exact (e₀.bill (c:=c) t₀).trans (Nat.mul_le_mul_right _ (by omega))
  intro c
  have k := Ridge.rows_pos v q c
  have a₀ := e₀.charge (c:=c) p₀ t₀
  have m := Nat.mul_le_mul_right (rows₀ c) x₀
  rw [Nat.add_mul] at a₀ m
  omega

end Cloth
end NR15.Flag.Aux.Station.Menu

