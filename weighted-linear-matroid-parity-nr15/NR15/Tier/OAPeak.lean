import NR15.Tier.OASecond
/-! Admissibility and maximality of the selected arm in a
hub-only piece. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.OA
open NR53 NR53.Skew Matrix Finset NR15.Root.Schur
open NR15.Root.Flag NR15.Root.DNS NR15.Root.DNS.Spine
open scoped Classical
variable {F I : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {h : I → I} {ρ ι κ : I → ℕ}
  {S T Q U X Y Z : Finset I} {f c g x y : I → F} {i j : I}
  {A B C : Sequence I F} {v : Note I F}

variable (p : Cut K h S T ι) (u : UnitStar h i S)
    (l : Later K {axis F i} T) (a : f i = 0)
    (lo : ∀ j, ρ (h j) ≤ ρ j)
include p u l a lo

theorem second_best (b : g ⬝ᵥ axis F i ≠ 0) (z : Peak K h S T f ρ ι i (some (j,Y))) :
    Best K h (S ∪ T) f ρ ι g ({i,j} ∪ Y) := by
  rw [Peak,Probe] at z
  obtain ⟨m,n,⟨t,v⟩,d⟩ := z
  have y := t.next
  have x := p.pair u m n
  refine ⟨(p.second u l a m n y).mpr ⟨b,t⟩,?_⟩
  intro Z r w
  obtain ⟨D,E,o,q,rfl⟩ := (p.decompose w).resolve_left (p.changed x y r)
  have e := p.earlier x.1 y.sub o.1 q.sub r
  obtain ⟨k,s,g,rfl⟩ := restricted u o
  have h := (p.second u l a s g q).mp w
  obtain rfl := arm u p.ord m s n (by rw [← (u.2 j).mp m]; exact lo j)
    e.1 (d _ s g E h.2)
  rw [v E (e.2 rfl) h.2]

theorem second {d : Option (I × Finset I)} (z : Peak K h S T f ρ ι i d) :
    Front K h S T f ρ ι (secondRow F i d) := by
  constructor
  · intro g v Q w
    rcases p.decompose w with y|⟨X,Y,m,n,rfl⟩
    · exact y
    obtain ⟨k,t,r,rfl⟩ := restricted u m
    have b := (p.second u l a t r n).mp w
    cases d with
    | none => exact False.elim (z _ t r _ b.2)
    | some d => exact False.elim (b.1 (v _ List.mem_cons_self))
  intro g v q
  cases d with
  | none => simp [Earliest,secondRow] at q
  | some d =>
    obtain ⟨j,Y⟩ := d
    obtain ⟨B,C,w,_,v₀⟩ := q
    have m : v ∈ secondRow F i (some (j,Y)) := by
      rw [w]; simp
    rw [secondRow,List.mem_singleton] at m
    subst v
    exact second_best p u l a lo v₀ z

end NR15.Tier.OA
