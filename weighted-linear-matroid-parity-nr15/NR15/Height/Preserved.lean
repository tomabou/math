import NR15.Height.Score
import NR53.ReleaseAxes
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Height

open NR53 NR53.Wedge NR53.Wedge.Spin Module
variable {F I : Type} [Field F]
local notation "V" => I → F
local notation "D" => Ext F (I → F)
local notation "Op" => Ext F (I → F) ≃ₗ[F] Ext F (I → F)
variable {θ η : Option ℤ} {a b c l w u : ℤ} {i j k : I}
  {p q s : I → ℤ} {X Y : List I}
variable [DecidableEq I]
variable {x y z : Ext F (I → F)} {A : Form F (I → F)} {L : Set I} {v : I → F}
variable [Fintype I] {r : v j = 1}
open NR53.Skew
variable {α β : Structure I} {H : Form F (I → F)} {ρ π : I → ℤ}
  {B E : Ext F (I → F) ≃ₗ[F] Ext F (I → F)} {Z : List I}
variable {κ : Archive F I} {cut : ℕ → Option ℤ} {m n : ℕ}

/-- An exterior vector whose scalar readings agree with the original
word on every test that is zero on the cheaper proper selections. -/
structure Preserved (θ : Option ℤ) (α : Structure I) (π p ρ : I → ℤ) (B : Op)
    (X : List I) (w : ℤ) (x : D) : Prop where
  place : OnAxes α.zone x
  exact : Exact α B ρ X x
  bound : Space θ p (budget π X w) x
  idle : X = [] → w = 0 ∧ x = 1

theorem unit (θ : Option ℤ) (π p ρ : I → ℤ) (a : Confined B α.zone) :
    Preserved θ α π p ρ B [] 0 1 := by
  refine ⟨.unit,?_,?_,fun _ => ⟨rfl,rfl⟩⟩
  · intro f _; rw [raw_nil a]
  · exact Space.init F θ p [] (by exact ⟨0,rfl⟩)

theorem both (f : Preserved θ α π p ρ B X w x) (g : Preserved θ β π p ρ E Y u y)
    (a : Confined B α.zone) (b : Confined E β.zone)
    (d : Disjoint α.zone β.zone) (c : Pick α X) (e : Pick β Y) :
    Preserved θ (.merge α β) π p ρ (B.trans E) (X++Y) (w+u) (x*y) := by
  refine ⟨(f.place.more Set.subset_union_left).product (g.place.more Set.subset_union_right),
    f.exact.combine g.exact a b d c e,?_,?_⟩
  · by_cases h : X = []
    · obtain ⟨rfl,rfl⟩ := f.idle h
      rw [one_mul,zero_add,h,List.nil_append]; exact g.bound
    by_cases k : Y = []
    · obtain ⟨rfl,rfl⟩ := g.idle k
      rw [mul_one,add_zero,k,List.append_nil]; exact f.bound
    rw [← fork h k]
    exact f.bound.combine g.bound
  · intro z
    obtain ⟨r,t⟩ := List.append_eq_nil_iff.mp z
    rw [(f.idle r).1,(g.idle t).1,(f.idle r).2,(g.idle t).2,zero_add,mul_one]
    exact ⟨rfl,rfl⟩

theorem adjust {π' : I → ℤ} (f : Preserved θ α π p ρ B X w x) (c : Pick α X)
    (a : ∀ i ∈ α.zone, π i = π' i ∧ p i = q i) :
    Preserved θ α π' q ρ B X w x := by
  refine ⟨f.place,f.exact,?_,f.idle⟩
  have d := f.bound.region f.place (q:=q) (fun i g => (a i g).2)
  rwa [budget,Rule.reweight _ π π' (fun i h => (a i (c.belongs i h)).1)] at d


end NR15.Height
