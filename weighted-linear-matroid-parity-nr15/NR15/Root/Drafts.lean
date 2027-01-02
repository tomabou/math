import NR15.Root.Transitions

/-! Two-probe transfer through a rank-one interface. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Flag
open NR53 NR53.Skew Matrix Finset Schur
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {h : I → I}
  
  {S T Q U : Finset I}


namespace Symbol
open NR15.DP Finset
variable {V R X Y P Q U₀ N : Finset ℕ}
    {A B : Columns F} {a b c d : Col F} {i j k n : ℕ} {r : F}

variable {u v w : ℕ → ℕ}

variable {L M : Log F} {t : Tag F} {e : Hint F} {S₀ : Option (Finset ℕ)}

variable {Z Z' Z₀ : Finset ℕ} {p : ℕ → Prop} {out : ℕ → Finset ℕ}

variable {H₀ : Log F} {D₀ W : Finset ℕ} {l : ℕ}

namespace Sheet
variable {x y z x₀ x₁ x₂ : Sheet F}

def draft (x : Sheet F) (a : Col F) (t : Tag F) : Sheet F :=
  { x with
    free := x.free + 1
    named := insert x.free x.named
    cols := Function.update x.cols x.free a
    ink := Function.update x.ink x.free (x.ink t.1)
    expression := Function.update x.expression x.free t }

variable (p₀ : Paper X x)
include p₀

theorem Paper.new : x.free ∉ x.named := fun m => (p₀.early _ m).false

theorem Paper.draft_ext (a : Col F) (t : Tag F) : Extends x (x.draft a t) :=
  ⟨subset_insert ..,Subset.refl _,Nat.le_succ _,
    fun _ m => Function.update_of_ne (p₀.early _ m).ne _ _,
    fun _ m => Function.update_of_ne (p₀.early _ m).ne _ _,
    .refl _,fun _ m => Function.update_of_ne (p₀.early _ m).ne _ _,rfl⟩

theorem Paper.draft (q : a 1 = 0) (h : Present (Symbol.normal X) a)
    (s : ∀ i ∈ Symbol.normal X, a i ≠ 0 → x.ink t.1 = x.paint i) :
    Paper X (x.draft a t) := by
  have e := p₀.draft_ext a t
  refine ⟨?_,?_,?_,?_,?_,?_,p₀.via.trans e.sub,?_⟩
  · intro i m
    rcases mem_insert.mp m with rfl|g
    · exact Nat.lt_succ_self _
    exact Nat.lt_succ_of_lt (p₀.early _ g)
  · intro i m
    obtain ⟨v,w,g⟩ := p₀.separate _ m
    exact ⟨v,Nat.lt_succ_of_lt w,fun d => (mem_insert.mp d).elim w.ne g⟩
  · intro i
    by_cases u : i = x.free
    · subst i; simp [Sheet.draft,q]
    simp [Sheet.draft,u,p₀.placeholder]
  · intro i m
    rcases mem_insert.mp m with rfl|g
    · simpa [Sheet.draft] using h
    rw [e.values _ g]; exact p₀.normal _ g
  · intro i m k s l
    rcases mem_insert.mp m with rfl|g
    · exact ((p₀.early _ (p₀.via s)).not_ge l).elim
    rw [e.values _ g]; exact p₀.upper _ g _ s l
  · intro i m
    rcases mem_insert.mp m with rfl|g
    · simpa [Sheet.draft] using s
    rw [e.values _ g,e.mono _ g]
    exact p₀.match_ _ g
  intro i h
  exact p₀.untouched _ (fun n => h (e.sub n))

theorem Paper.draft_lead (a : Col F) (t : Tag F) :
    (x.draft a t).lead = insert x.free x.lead := by
  change (insert x.free x.named).image x.link = _
  rw [image_insert,p₀.untouched _ p₀.new]; rfl

omit p₀ in
theorem Good.unused (g : Good X x) : x.free ∉ x.lead :=
  fun e => g.1.new ((g.2.leaders_iff.mp e).1)

end Sheet
end Symbol
end NR15.Root.Flag
