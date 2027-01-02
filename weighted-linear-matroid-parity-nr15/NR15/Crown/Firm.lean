import NR15.Crown.Old

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Crown

open NR15.Ridge
open NR53 NR53.Front Skew Skew.Hubs Wedge Phys
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle
open NR15.Tide
variable {F : Type} [Field F] [DecidableEq F] {n k l m : ℕ}
  {U H Y : Type} [Fintype U] [Fintype H] {B : Family F (Fin n) U} {A : Hubs B H}
  {P : H → FamilyOut F (Fin n)} {q : Fin n → Y}
  {z z' : Cabinet F} {f : Mem Bool} {i j : Fin n}
  {ι : Type*} {price : ι → ℝ}
open Matrix
variable {X : Type} {τ : Reprice.Task X n} {R T : ℕ} {v v' : Grid F}
  {r : NR53.Repair.Actual.Middle.Layer F n} {e : NR53.Repair.Actual.Middle.Segment} {x : Fin n → F}
  {K C D G : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}

variable {a b c : Deck F n} {d t o : ℕ} {u y : Fin n → F} {i₀ : Fin n}
  {p s : Fin n → ℤ} {L : Set (Fin n)} {h h' : Fin n → Pile F} {P₀ : FamilyOut F (Fin n)}
  {l₀ : List (Cabinet F)}
variable {δ μ : Fin n → ℕ}
open Classical
variable {w : Look A z P}
variable {L₁ L₂ : List (Stroke F n)} {r₀ : Stroke F n}
variable {π ρ σ γ : Fin n → ℤ} {χ : Fin n → Bool}

structure Firm (a : Deck F n) (χ : Fin n → Bool) : Prop extends Aligned a where
  sums : Sums a
  color : ∀ i d, d < high a i → coeff a d i ≠ 0 → χ (Ridge.tip a d i) = χ i
  span : ∀ i d, d ≤ high a i → ∀ j ∈ zone a d i,
    Ridge.duration (a.pole i) d = Ridge.duration (a.pole j) d ∧
    ∀ t ≤ d, Ridge.tip a t i = Ridge.tip a t j

theorem formation (w₀ : Listed q root z K M) (p₀ : Aligned (deck n z))
    (k₀ : Sums (deck n z)) : Firm (deck n z) (shade n z) := by
  obtain ⟨_,_,_,_,_,A,b,h,t⟩ := w₀
  obtain ⟨P,v⟩ := b.shelves
  have k : (deck n z).pin = Wedge.home A := h
  have y (i : Fin n) : (deck n z).pin i = A.hub (A.ofAxis i) := congrFun k i
  refine ⟨p₀,k₀,?_,?_⟩
  · intro i d l e
    rw [Ridge.tip,y]
    exact side_shade z (tint (v (A.ofAxis i)) (fun i _ => b.valid i)
      (i:=i) rfl (d:=d) l e)
  intro i d g j m
  have c := p₀.agree m.1 g m.2
  rw [k] at c
  have o := (home_iff A j i).mp c
  have t := m.2
  rw [Ridge.tip,Ridge.tip,y,y,o] at t
  have p := neighbours (v (A.ofAxis i)) (fun i _ => b.valid i)
    (i:=i) (j:=j) rfl o g m.1 t.symm
  refine ⟨p.1,fun k h => ?_⟩
  rw [Ridge.tip,Ridge.tip,y,y,o]
  exact p.2 _ h

theorem Firm.subset (u₀ : Firm a χ) (g₀ : t ≤ d) (w₀ : d ≤ high a i) :
    zone a d i ⊆ zone a t i :=
  fun j v => ⟨g₀.trans v.1,((u₀.span _ _ w₀ _ v).2 _ g₀).symm⟩

theorem cell_base (u₀ : Sums a) (g₀ : d+1 < high a i) :
    depot a d i = depot a (d+1) i + Ridge.duration (a.pole i) (d+1) ∧
    (Ridge.tip a (d+1) i ≠ i → base a π (d+1) i = base a π d i + Ridge.duration (a.pole i) (d+1)) := by
  let h := a.pole i
  have k : d+1 < h.2.1 := g₀
  let j := h.2.1-(d+1)
  have y : 0 < j := Nat.sub_pos_of_lt k
  have m : cached h d = Pile.prefixAt h (j+1) := (Pile.prefix_succ h j).symm
  have l : cached h (d+1) = Pile.prefixAt h j := by
    rw [Pile.prefixAt,ite_eq_right y.ne']
    simp only [j,cached,Ridge.cell,Nat.sub_sub]
  have e : j < h.2.1 := Nat.sub_lt (by omega) (by omega)
  have a₀ : Ridge.duration h (d+1) = (h.2.2 j).1 := rfl
  have v : Pile.Sums i.val h := u₀ _
  change ((cached h d).1:ℤ) = (cached h (d+1)).1 + Ridge.duration h (d+1) ∧ _
  refine ⟨by rw [a₀,m,l,v j e]; simp,?_⟩
  intro c
  have o : i.val ≠ (h.2.2 j).2.1 := by
    intro b
    change tag i (h.2.2 j).2.1 ≠ i at c
    rw [← b,tag_fin] at c
    exact c rfl
  unfold base
  simp only [show a.pole i = h from rfl,m,l,v j e,ite_eq_right o,a₀]
  omega


end NR15.Crown
