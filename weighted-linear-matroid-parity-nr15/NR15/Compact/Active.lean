import NR15.Compact.Use

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Compact

open NR53 NR15.Shear Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ}
  {n i j k l t u N D H b c : ℕ} {δ : ℝ}
  {g : Mem Bool} {x : Chart F} {A : Grid F} {q : Grid ℤ}
variable {d : Directory}

variable {p : Mouth.Scale} {a a₀ a₁ : Ridge.Deck F n} {π : Fin n → ℤ} {χ : Fin n → Bool}
  {h : Fin n} {m : Fin n → ℕ} {w z : Mouth.Glass F} {f : Mem ℤ}
  {L : List (Ridge.Stroke F n)} {G : Matrix (Fin n) (Fin n) F} {X : ℕ → Fin n → F}


def keep (w : Mouth.Glass F) (u : ℕ) :=
  tab false u (fun i => decide (i = 0) || decide (0 < w.2.2 i))

def index (w : Mouth.Glass F) (u : ℕ) := build (keep w u) u

theorem keep_iff (y : Mouth.Reads a m w) (i : Fin n) (e : i.val < u) :
    keep w u i.val ↔ i.val = 0 ∨ 0 < m i := by
  rw [keep,tab_in _ _ e,Bool.or_eq_true,y.level,decide_eq_true_eq,decide_eq_true_eq]

theorem amount (y : Mouth.Reads a m w) (e : u ≤ n) :
    count (index w u) ≤ 1 + #((Rim.front n u).filter fun i => 0 < m i) := by
  let S := (Rim.front n u).filter fun i => 0 < m i
  have z := (built (keep w u) u).size
  rw [index,z]
  change #((range u).filter (fun i => keep w u i)) ≤ 1 + #S
  have v : (range u).filter (fun i => keep w u i) ⊆ {0} ∪ S.image Fin.val := by
    intro i t
    obtain ⟨l,r⟩ := mem_filter.mp t
    let j : Fin n := ⟨i,(mem_range.mp l).trans_le e⟩
    rcases (keep_iff y j (mem_range.mp l)).mp r with h|h
    · exact mem_union_left _ (mem_singleton.mpr h)
    exact mem_union_right _ (mem_image.mpr ⟨j,mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,mem_range.mp l⟩,h⟩,rfl⟩)
  exact (card_le_card v).trans ((card_union_le ..).trans
    (Nat.add_le_add (card_singleton _).le card_image_le))

theorem accepted (y : Mouth.Reads a m w) (l₀ : 0 < size x)
    (e : Mouth.Marks p a m χ π h x) :
    Closed (index w (size x)) x := by
  have p₀ := built (keep w (size x)) (size x)
  have y₀ : keep w (size x) 0 := by simp [keep,l₀]
  refine ⟨p₀,lt_of_le_of_lt (Nat.zero_le _) (p₀.right 0 l₀ y₀).1,?_⟩
  intro k l i u v
  let j : Fin n := ⟨i,u.trans_le e.rows.1⟩
  obtain ⟨z,_,b,o⟩ := e.active (i:=j) l u v
  have r := z.trans_le (Mouth.bounded ..)
  rw [o]
  exact ⟨(keep_iff y j u).mpr (.inr (Nat.zero_lt_of_lt r)),
    (keep_iff y _ b).mpr (.inr (Nat.zero_lt_of_lt (e.scope.pivot r).1))⟩


end NR15.Compact
