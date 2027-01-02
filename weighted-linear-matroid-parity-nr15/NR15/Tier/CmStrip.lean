import NR53.StripProgram
import NR53.FirecrestOwners
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Strip
open NR53 Matrix Finset Skew Skew.Fan Rack Ordinary NR53.Force NR53.Force.Panel NR53.Force.Heavy
open scoped Classical
variable {F : Type} [Field F]
  {I : Type} {x : Heavy F} {y : Ids × Ids}
  {B : Matrix (Bool ⊕ I) (Bool ⊕ I) F}
  {D : Fan I (Fin x.count) (Fin x.h)} {f : Fin x.p × Bool → I}
  {row : Bool ⊕ I → Bool} {num : Bool ⊕ I → ℕ} {k i n : ℕ}
  {J : Type*} {T : J → ℝ}


/-- The heavy child has one arm port. Candidate coordinates of either
colour have the same port number. -/
def Common (x : Heavy F) (D : Fan I (Fin x.count) (Fin x.h)) : Prop :=
  ∀ i j, D.side (x.lft i) = D.side (x.rgt j)

def nil := (0,fun _ : ℕ => 0)
def rows (x : Heavy F) (k : ℕ) : Ids × Ids := (x.band k,nil)
def cols (x : Heavy F) : Ids × Ids := (nil,(x.b,tab 0 x.b id))

theorem none (j : ℕ) : Records j nil :=
  ⟨fun _ w => False.elim (Nat.not_lt_zero _ w),fun _ w => False.elim (Nat.not_lt_zero _ w)⟩

theorem rowRange (x : Heavy F) (k : ℕ) : Ranges x (rows x k) :=
  ⟨band_records ..,none _⟩

theorem colRange (x : Heavy F) : Ranges x (cols x) :=
  ⟨none _,fun i w => (tab_in 0 id (show i < x.b from w)).trans_lt w,
    fun i w j u e => (tab_in 0 id (show i < x.b from w)).symm.trans
      (e.trans (tab_in 0 id (show j < x.b from u)))⟩

theorem locate (g : Fringe x D f row num B) (a : Common x D)
    {C : Set (Fin x.count)} (b : Arraying.allowed D C) :
    C ⊆ Set.range (colRange x).embed ∨
      ∃ k < x.partsNo, C ⊆ Set.range (rowRange x k).embed := by
  by_cases l : ∃ i, x.lft i ∈ C
  · obtain ⟨i,v⟩ := l
    obtain ⟨k,w,j,t,e⟩ := place_row (x:=x) i.isLt
    refine .inr ⟨k,w,fun z m => ?_⟩
    rcases parts z with h|⟨u,rfl⟩|⟨u,rfl⟩
    · exact ⟨_,Fin.ext ((rowRange x k).light _ h)⟩
    · rw [b.1 m v (g.ltag u i)]
      exact ⟨_,Fin.ext (((rowRange x k).leftAt j t).trans (congrArg (x.q+·) e))⟩
    rw [b.1 m v (a i u).symm]
    exact ⟨_,Fin.ext (((rowRange x k).leftAt j t).trans (congrArg (x.q+·) e))⟩
  refine .inl fun z m => ?_
  rcases parts z with h|⟨u,rfl⟩|⟨u,rfl⟩
  · exact ⟨_,Fin.ext ((colRange x).light _ h)⟩
  · exact (l ⟨u,m⟩).elim
  exact ⟨_,Fin.ext (((colRange x).rightAt u.val u.isLt).trans (congrArg (x.q+x.a+·) (tab_in 0 id u.isLt)))⟩

end NR15.Strip
