import NR53.FoldForest
import NR53.DuoFold

/-! Adjacent entries of the first fold have distinct center-domain pairs. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge
open Matrix Finset Module Skew
variable {F I : Type} [Field F]
local notation "V" => I → F
local notation "P" => (I → F) × Dual F (I → F)
local notation "D" => Ext F (I → F)
local notation "Op" => Ext F (I → F) ≃ₗ[F] Ext F (I → F)
namespace Spin
variable {B E : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
variable [DecidableEq I] {p s q t u d : I → ℤ} {w b : ℤ} {x y : Ext F (I → F)}
  {i j k a : I} {l : ℤ} {X Y : List I} {v : I → F}
  {T U : Ext F (I → F) →ₗ[F] Ext F (I → F)}
  {A : Form F (I → F)} {L : Set I}
variable [Fintype I] {M N : Submodule F (Ext F (I → F))}
  {G R : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
variable {p' s' q' t' : I → ℤ}
variable {J : Set I}
variable {b' w' : ℤ}
variable {A₀ A₁ C₀ C₁ : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
  {Z Z' : List I}
variable {h : v j = 1} {δ : I → F} {P₀ Q₀ P₁ : FamilyOut F I}
  {D₀ D₁ : Set (Ext F (I → F))}
variable {Q₁ : FamilyOut F I} {π π' : I → ℤ}
  {z z' : Ext F (I → F)}
variable {α β : Structure I} {r : Bool}
variable {W : List I} {K H : Form F (I → F)}
variable {C Z₀ Z₁ : Form F (I → F)} {ρ : I → I → Prop}
variable {f : Dual F (I → F)} {M₀ M₁ : (I → F) ≃ₗ[F] (I → F)}
open scoped Classical
variable {v' : I → F} {l' : ℤ} {h' : v' j = 1} {o : ℕ}
namespace Fold
variable {a b c : Slip F I} {xs ys zs : List (Slip F I)}
variable {m : I} {f₀ : I → F}

section

def Firm : List (Slip F I) → Prop
  | [] => True
  | a::xs => (∀ b ys, xs = b::ys → ¬ Joins a b) ∧ Firm xs

omit [Fintype I] in
theorem Firm.push (f : Firm xs) (a : Slip F I) : Firm (insert a xs) := by
  cases xs with
  | nil => simp [insert,Firm]
  | cons b xs =>
    rw [insert]
    split
    · rw [Firm] at f ⊢
      exact f
    next e =>
      rw [Firm]
      refine ⟨?_,f⟩
      intro u v g
      obtain ⟨rfl,rfl⟩ := List.cons.inj g
      exact e

omit [Fintype I] in
theorem folded_firm (xs : List (Slip F I)) : Firm (fold xs) := by
  induction xs with
  | nil => trivial
  | cons a xs ih => exact ih.push _

omit [Fintype I] [DecidableEq I] in
theorem Firm.both (f : Firm (xs++ys)) : Firm xs ∧ Firm ys := by
  induction xs with
  | nil => exact ⟨trivial,f⟩
  | cons a xs ih =>
    rw [List.cons_append,Firm] at f
    have t := ih f.2
    exact ⟨⟨fun b zs h => f.1 b _ (by rw [h];rfl),t.1⟩,t.2⟩

omit [Fintype I] [DecidableEq I] in
theorem Firm.touch (f : Firm (a::b::xs)) (z : a.domain = b.domain) : a.center ≠ b.center :=
  fun w => f.1 b xs rfl ⟨w,z⟩

end

/-! The output of a component on two axes has length at most six, independently of the number of pivot switches. -/
section
variable {R S : Four F}
variable {a₀ b₀ : I}
variable {r₀ r₁ u₀ : ℤ}
variable [DecidableEq F]

omit [Fintype I] in
theorem short_zone (g : SingleZone L xs) : SingleZone L (short xs) := by
  induction xs with
  | nil => exact g
  | cons a xs ih =>
    have z := g a (List.mem_cons_self ..)
    have m := ih (fun b y => g _ (List.mem_cons_of_mem _ y))
    rw [short]
    cases t : short xs with
    | nil => simpa [spliceTwo,SingleZone]
    | cons b ys =>
      rw [t] at m
      rw [spliceTwo]
      split
      next e =>
        have v : ({a.center,b.center} : Set I) = L := e.2.2.1.symm.trans z
        intro d h
        rcases List.mem_append.mp h with s|s
        · have f := (Set.pair_comm b.center a.center).trans v
          simp only [rewriteTwo,six,List.mem_cons,List.not_mem_nil,or_false] at s
          rcases s with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact v | exact f
        exact m d (List.mem_cons_of_mem b (List.mem_of_mem_drop s))
      intro d h
      rcases List.mem_cons.mp h with rfl|y
      · exact z
      exact m _ y

omit [Fintype I] [DecidableEq I] in
theorem SingleZone.tail (g : SingleZone L (a::xs)) : SingleZone L xs :=
  fun _b y => g _ (List.mem_cons_of_mem _ y)

omit [Fintype I] in
theorem short_six (g : SingleZone {i,j} xs) (u : Under {i,j} xs) (f : Firm xs) :
    (short xs).length ≤ 6 := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons a xs ih =>
    have l := ih g.tail (fun b y => u _ (List.mem_cons_of_mem _ y)) f.2
    rcases l.eq_or_lt with l|l
    · cases xs with
      | nil => contradiction
      | cons b xs =>
        obtain ⟨c,ys,w,h,q⟩ := short_top b xs
        have r := g _ (List.mem_cons_self ..)
        have s := g.tail _ (List.mem_cons_self ..)
        have z : SingleZone {i,j} (c::ys) := w ▸ short_zone g.tail
        have t : a.center ≠ c.center := by rw [h];exact f.touch (r.trans s.symm)
        have x : a.center ∈ ({i,j} : Set I) := (u a (List.mem_cons_self ..)).2
          (u _ (List.mem_cons_self ..)).1
        have b' := u b (by simp)
        have y : c.center ∈ ({i,j} : Set I) := by rw [h];exact b'.2 b'.1
        rw [w,List.length_cons] at l
        have l' : ys.length = 5 := by omega
        have d : Fits a c ys := ⟨l'.ge,t,r.trans (pair_fills x y t).symm,
          (q.trans s).trans r.symm,by rw [r,List.take_of_length_le l'.le];exact z.tail⟩
        rw [short,w,spliceTwo,ite_eq_left d,List.drop_eq_nil_of_le l'.le,List.append_nil]
        exact le_refl _
    · exact (short_cost _ _).trans l

end

end Fold
end Spin

end NR53.Wedge
