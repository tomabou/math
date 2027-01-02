import NR15.Root.BeginOrigin

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Board.Begin
open NR53 NR15.Run Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.Fieldwork
open NR53.Wedge
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
variable {F I J : Type} [Field F] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {Y : J → Type} [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
  {a b c o : ∀ i, Y i} {rank : ∀ i, Y i → ℕ} {i j : J} {k : I} {X : Finset J} {Z U W : Finset I}
  {M : Matrix (Plain I Y) (Plain I Y) F}
  {K B : Matrix (Axis I Y) (Axis I Y) F} {χ : Axis I Y → Bool}
  {S T Q D E G : Finset (Axis I Y)} {x y z : Axis I Y} {h p : Axis I Y → Axis I Y}
open Stroll Marks Port Gate.Track
variable [DecidableEq F] {γ : Plain I Y → Bool} {id : Plain I Y → ℕ}
    {v : Port.View F} {y₀ y₁ : Port.Answer} {s t : Stack}
    {l n m : ℕ} {D₀ D₁ : Port.Factors F} {A L : Grid F} {ε : ℝ}
    {N R G X₀ k₀ k₁ p₀ q₀ p₁ q₁ p₂ q₂ : ℕ}
    {kit : Kit} {level : Level} {cache cache' : Cache F} {rep : Gate.Horizon.Report F}
    {P H : Finset ℕ} {H₀ : Finset J} {V₀ : Finset I}
    {u u₁ u₂ u₃ : Place (Axis I Y) F} {j₀ : ℕ}
    {δ : 0 < ε} {s₀ : Phase.Pair F} {bench : Cargo.Desk F}

variable {thin sum bill : ℕ}



variable {d ℓ : ℕ} (init : Board.Setup M W o rank γ id v)


def complex (Y : J → Type) [∀ i, Fintype (Y i)] :=
  univ.filter fun i => 1 < Fintype.card (Y i) - 1

theorem fork (r : Realm rank o a S h) (p : x ∈ S) (f : Cargo.Fork h x) :
    x ∈ (complex Y).image (pivot I o a) := by
  obtain ⟨y,z,l,t,u,v,s⟩ := f
  have q : h x = x := l ▸ r.idem y
  have y₀ : y ∈ S := r.all _ p _ (l.trans q.symm)
  have z₀ : z ∈ S := r.all _ p _ (t.trans q.symm)
  obtain ⟨i,b,rfl⟩ := r.left y₀ (by rwa [l])
  obtain ⟨j,c,rfl⟩ := r.left z₀ (by rwa [t])
  have a₁ := (r.atTip y₀).1.symm.trans l
  have a₂ := (r.atTip z₀).1.symm.trans t
  obtain rfl := pivot_eq.mp (a₁.trans a₂.symm)
  have h₁ : a i ≠ b i := r.fresh y₀
  have h₂ : a i ≠ c i := r.fresh z₀
  have h₃ : b i ≠ c i := fun w => s (tip_eq.mpr ⟨rfl,w⟩)
  have size : ({a i,b i,c i} : Finset (Y i)).card ≤ Fintype.card (Y i) :=
    card_le_univ _
  rw [card_insert_of_notMem (by simp [h₁,h₂]),card_insert_of_notMem (by simp [h₃]),
    card_singleton] at size
  exact mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,by omega⟩,a₁⟩

theorem rich_bound (r : Realm rank o a S h) :
    (Cargo.rich h χ S).card ≤ (Spine.dark χ S).card + (complex Y).card := by
  have y : Cargo.rich h χ S ⊆ Spine.dark χ S ∪ (complex Y).image (pivot I o a) := by
    intro x m
    obtain ⟨p,b|f⟩ := Cargo.in_rich.mp m
    · exact mem_union_left _ (mem_filter.mpr ⟨p,b⟩)
    exact mem_union_right _ (fork r p f)
  exact (card_le_card y).trans ((card_union_le _ _).trans
    (Nat.add_le_add le_rfl card_image_le))

include init
theorem bounded (size : (complex Y).card ≤ R) (v₀ : black v ≤ R) :
    (stars I rank o).card ≤ total v ∧
    (Cargo.rich (owner I rank o) (color γ) (stars I rank o)).card ≤ 2*R := by
  have a : stars I rank o ⊆ world rank o o W := realm_world (all_stars ..)
  have m := card_le_card (show Spine.dark (color γ) (stars I rank o) ⊆
    Spine.dark (color γ) (world rank o o W) from filter_subset_filter _ a)
  have y : (Spine.dark (color γ) (world rank o o W)).card = black v := init.blacks.size.symm
  exact ⟨(card_le_card a).trans_eq init.base_length,(rich_bound (all_stars ..)).trans (by omega)⟩

end NR15.Root.Board.Begin
