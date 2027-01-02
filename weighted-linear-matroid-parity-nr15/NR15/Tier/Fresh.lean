import NR15.Tier.Marker
import NR15.Tier.PaletteCost
/-! The sparse representation of the finished projected family. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Deal
open NR53 NR15.Tier.Stream Trim SignedTerminal
variable {F : Type} [Field F] [DecidableEq F] (x : Hand F)

theorem fresh_mem (c : Ids) (v : Index) (t : ℕ) :
    Center (freshCenter c v) t ↔ Center c t ∨ ∃ j < v.1, v.2.1 j+1 = t := by
  simp only [Center,freshCenter]
  constructor
  · rintro ⟨i,p,e⟩
    rw [tab_in _ _ p] at e
    split at e
    · exact Or.inl ⟨i,by assumption,e⟩
    exact Or.inr ⟨i-c.1,by omega,e⟩
  rintro (⟨i,h,e⟩|⟨j,h,e⟩)
  · have u : i < c.1+v.1 := by omega
    exact ⟨i,u,by rw [tab_in _ _ u,ite_eq_left h,e]⟩
  have u : c.1+j < c.1+v.1 := by omega
  exact ⟨c.1+j,u,by rw [tab_in _ _ u,ite_eq_right (by omega),Nat.add_sub_cancel_left,e]⟩

theorem fresh_at (c : Ids) (k : Axis x) :
    Center (freshCenter c (changeList x)) (spot x k) ↔
      Center c (spot x k) ∨ marked x (spot x k) = true := by
  rw [fresh_mem]
  apply or_congr_right
  rw [spot,marked,Nat.add_sub_cancel]
  constructor
  · rintro ⟨j,p,e⟩
    rw [← Nat.add_right_cancel e]
    exact ((numbered_changes x).lower _ p).2.1
  intro t
  obtain ⟨h,e⟩ := (numbered_changes x).upper _ (number x k).isLt t
  exact ⟨_,h,congrArg Nat.succ e⟩

def Compact (x : Hand F) (s : Saved F) (n : ℕ) :=
  Shape n (query x s) (palette s).2.1 (palette s).2.2 (spot x) (palette s).1

variable {x} {Z : Chart.Form F (pairs x)} {y : Output}
namespace Profile
variable (p : Profile x Z y)
include p

theorem packed : Shape y.1 (pack x y) (colors x y).2.1 (colors x y).2.2
    (spot x) (colors x y).1 := by
  have h := p.shape.precomp (face x).symm
  have e : (Builder.placeNo (x:=scene x) (W:=Pale x) (address x)) ∘ (face x).symm =
      spot x := funext fun i => congrArg Nat.succ (address_back x i)
  rw [← e]
  exact h

theorem compact : Compact x (save x y) y.1 := by
  refine p.packed.extend (marked x) (d:=freshCenter (colors x y).1 (changeList x)) ?_
    (fresh_at x _) ?_
  · intro k
    let d := freshCenter (colors x y).1 (changeList x)
    have t : Center d (d.2 k.val) := ⟨k.val,k.isLt,rfl⟩
    rcases (fresh_mem _ _ _).mp t with ⟨i,v,r⟩|⟨j,e,r⟩
    · obtain ⟨l,w⟩ := p.packed.center ⟨i,v⟩
      exact ⟨l,w.trans r⟩
    exact ⟨moved x ⟨j,e⟩,(congrArg Nat.succ (moved_num x _)).trans r⟩
  intro i k nz m
  rw [marked,spot,Nat.add_sub_cancel] at m
  rw [spot,query_eq _ _ p.pos.pos,edited,ite_eq_right m] at nz
  split_ifs at nz <;> first | contradiction | exact nz

theorem common_bound (h : changed x ≤ 4*rows x+3) :
    (palette (save x y)).1.1 ≤ 17*(rows x+1) := by
  have a : (colors x y).1.1 ≤ 13*(rows x+1) := p.valid.center_bound _
  change (colors x y).1.1 + changed x ≤ _
  omega

end Profile
end NR15.Tier.Deal
