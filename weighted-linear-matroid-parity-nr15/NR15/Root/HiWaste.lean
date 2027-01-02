import NR15.Root.HiFolio

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 Finset
open scoped Classical

namespace Logbook
open NR53.Front NR53.Phys NR53.Branched NR53.Branched.Refill
open NR53.Repair.Actual NR15.Canopy NR15.Cedar
variable {F : Type} [Field F] [DecidableEq F] {n k l a b t s h : ℕ}
  {i j : Fin n} {f g : Replace.Packet F}
  {p q : Pile F} {x y : Cabinet F}
  {A B : Matrix (Fin n) (Fin n) F} {r w : Fin n → Fin n}
local notation "P" => Old.area n f
local notation "U" => Prod.fst f
local notation "Q" => Old.area n g
local notation "V" => Prod.fst g
open NR53.Phys.Bands NR15.Flag.Ordered NR15.Flag.Aux
open NR53.Phys.Bands.Level (depth past label)

variable {R N : ℕ} {Y : Node n → Finset (Fin n)} {S : Finset (Node n)}

theorem retired (g : ∀ a ∈ S, ¬ keeps (log n) a)
    (q : ∀ a ∈ S, ∀ i ∈ Y a, i ∈ Level.cell x a.2 a.1 ∧ i.val < N) :
    ∑ a ∈ S, #(Y a) ≤ 4*N := by
  let m := fun u : (Σ _ : Node n, Fin n) => (u.1.2,u.2.val)
  have y : ∀ u ∈ S.sigma Y, m u ∈ range 4 ×ˢ range N := by
    rintro ⟨a,i⟩ u
    obtain ⟨s,v⟩ := mem_sigma.mp u
    exact mem_product.mpr ⟨mem_range.mpr (lt_of_not_ge (g a s)),mem_range.mpr (q a s i v).2⟩
  have l : Set.InjOn m (↑(S.sigma Y)) := by
    rintro ⟨⟨j,a⟩,i⟩ b ⟨⟨k,c⟩,r⟩ d e
    obtain ⟨u,v⟩ := Prod.mk.inj (show (a,i.val) = (c,r.val) from e)
    subst c
    have h := Fin.ext v
    subst r
    obtain ⟨p,t⟩ := mem_sigma.mp b
    obtain ⟨p',t'⟩ := mem_sigma.mp d
    have e : j = k := Level.separate (q _ p _ t).1 (q _ p' _ t').1
    subst k
    rfl
  rw [← card_sigma]
  exact (card_le_card_of_injOn m y l).trans (by rw [card_product,card_range,card_range])

theorem waste (h : n ≤ N) (q : Level.count x ≤ R) (S : Set (Fin n)) :
    losses N R x (log n) S ≤ 12*N*R := by
  let Z := (nodes n x).filter fun a => ¬ keeps (log n) a ∧ NR15.Flag.Aux.listed x a ∧ Disjoint (region x a : Set (Fin n)) S
  have m : ∀ a ∈ Z, ¬ keeps (log n) a := fun _ y => (mem_filter.mp y).2.1
  have r : ∑ a ∈ Z, #(region x a) ≤ 4*N := retired (x:=x) m
    (fun _ _ i y => ⟨Set.mem_toFinset.mp y,i.isLt.trans_le h⟩)
  have w : ∑ a ∈ Z, #(black x a) ≤ 4*R := retired (x:=x) m
    (fun _ _ _ y => ⟨Set.mem_toFinset.mp (mem_filter.mp y).1,(mem_filter.mp y).2.trans_le q⟩)
  unfold losses NR15.Flag.Aux.scaled
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  exact (Nat.add_le_add (Nat.mul_le_mul_left _ w) (Nat.mul_le_mul_left _ r)).trans (by
    exact le_of_eq (by ring))

end Logbook
end NR15.Root.High
