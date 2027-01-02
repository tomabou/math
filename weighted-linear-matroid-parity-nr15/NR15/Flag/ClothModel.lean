import NR15.Flag.ClothCost
import NR15.Flag.CanvasFrame

/-! The two probe lists can be external or the fresh contacts of
a complementary subtree. In the latter case we use the local price. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Ridge
open NR53 NR53.Packing NR53.Phys NR53.Phys.Bands NR53.Front Finset NR15.Run
open NR15.Tier.Fold
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n d f k l m b N R H h : ℕ}
  {x : Cabinet F} {i j : Fin n}
  {q r s : Slot x} {p : Level.Sound n x} {c : Bool}
open NR15.Flag.Ordered

open NR15.Flag.Aux.Station.Menu
variable {S L : ℕ} {a : Mix.Shelf}

def globalPrice (N R : ℕ) (p : Level.Sound n x) (q : Slot x) :=
  N*rows p q true + R*rows p q false

theorem global_le (N R : ℕ) (p : Level.Sound n x) (q : Slot x) :
    globalPrice N R p q ≤ 2*load N R p q := by
  obtain ⟨u,v⟩ := rows_high p q
  refine (Nat.add_le_add (Nat.mul_le_mul_left N u.le)
    (Nat.mul_le_mul_left R v.le)).trans ?_
  unfold load
  ring_nf
  omega

theorem large (p : Level.Sound n x) (q : Slot x) (c : Bool) :
    rows p q c ≤ rows p q false := by
  cases c
  · exact le_rfl
  exact card_le_card (filter_subset _ _)

theorem local_dark (p : Level.Sound n x) (q : Slot x) :
    rows p q true ≤ Level.count x := by
  let s := NR15.Tier.Fold.black x (Body p q)
  let g (i : s) : Fin (Level.count x) := ⟨i.val.val,(mem_filter.mp i.prop).2⟩
  have t : Function.Injective g := by
    intro i j e
    exact Subtype.ext (Fin.ext (show (g i).val = (g j).val from congrArg Fin.val e))
  change #s ≤ _
  simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective g t

variable (w : n ≤ N) (z : Level.count x ≤ R)
    (ord : Mix.Orderly a) (few₀ : ∀ c, (Mix.get a c).1 ≤ S*Cloth.width N R c)

include w z
theorem local_width (p : Level.Sound n x) (q : Slot x) (c : Bool) :
    rows p q c ≤ Cloth.width N R c := by
  cases c
  · exact (card_le_univ (Body p q)).trans ((Fintype.card_fin _).le.trans w)
  exact (local_dark p q).trans z

include ord few₀
theorem external (p : Level.Sound n x) (q : Slot x) :
    Cloth.Model N R S (globalPrice N R p q) (rows p q) a := by
  refine ⟨large p q,local_width w z p q,few₀,?_,ord⟩
  intro c
  refine (Nat.mul_le_mul_right _ (few₀ (!c))).trans ?_
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  cases c
  · exact Nat.le_add_left _ _
  exact Nat.le_add_right _ _

theorem internal (p : Level.Sound n x) (q : Slot x)
    (selected : ∀ c, (Mix.get a c).1 ≤ S*cloth p q c k l) :
    Cloth.Model N R S (parcel p q N R k l) (rows p q) a := by
  refine ⟨large p q,local_width w z p q,few₀,?_,ord⟩
  intro c
  refine (Nat.mul_le_mul (selected (!c)) (local_width w z p q c)).trans ?_
  rw [Nat.mul_assoc,Nat.mul_comm (cloth _ _ _ _ _)]
  apply Nat.mul_le_mul_left
  cases c
  · exact Nat.le_add_right _ _
  exact Nat.le_add_left _ _

end NR15.Flag.Aux.Ridge

