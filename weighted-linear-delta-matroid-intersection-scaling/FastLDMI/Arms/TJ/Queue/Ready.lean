import FastLDMI.Arms.TJ.Queue.Light

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Arms.TJ
open Polar Dag TF
noncomputable section
namespace Queue

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {d : Axis V} {h m : V → V} {B : Matrix V V K}
    {s t u v w D : Finset V} {g f x y r : V → K} {j k : V}
    {P M L R : List (Site V K)} {X Y : Site V K}
    {C : V → V → K} {l : List V}

open Portal


variable {I : Type} [Fintype I] [LinearOrder I] {v : I → V → K}
    {z : I → Finset V} {P L R : List (Band I V K)} {X Y : Band I V K}
    {a b : Finset I} {i p : I} {J : V → Board I K} {T : List (I × I)}

variable {A : Type} [Fintype A] [LinearOrder A] {π : A → V}
    {H : I → I → K} {S : Finset (Lane.Idx A I)} {a₀ b₀ : A}
    {p₀ : Lane.Idx A I × Lane.Idx A I}
open Lane Crowd Group

variable [DecidableEq K]

theorem Program.converts (g : Program h B s l C v z L J T π H)
    (y : H i p ≠ 0) : ∃ b, Lane.pos b ∈ lights (feed π J H) ∧ H i b ≠ 0 := by
  obtain ⟨a⟩ := g.nonempty
  have w := g.source.listed a
  have x := g.scheme.faces _ w
  obtain ⟨X,n,u⟩ := x.all i
  obtain ⟨P,R,e⟩ := List.append_of_mem n
  rw [← g.fit _ w] at y
  obtain ⟨Y,b,h⟩ := x.sparse _ _ _ e i u p y
  obtain ⟨j,y',m⟩ := g.bright (e.symm ▸ List.mem_append_left _ b)
  refine ⟨_,m,?_⟩
  rwa [← g.fit _ w,x.prior _ _ _ e _ u _ b _ y',← x.prior _ _ _ e _ u _ b _ h]

theorem Program.base (g : Program h B s l C v z L J T π H) (ρ : I → K) :
    Base (columns (fun a => J (π a)) H ρ) (lights (feed π J H)) univ := by
  refine ⟨g.upper _,subset_univ _,?_,?_⟩
  · intro x
    induction x using Lane.cases with
    | u a => intro; exact .inl one_ne_zero
    | v i =>
      intro b
      rcases (mem_filter.mp b).2 with h|⟨y,k⟩
      · exact (h rfl).elim
      right
      induction y using Lane.cases with
      | u a => exact ⟨src a,light_src,k⟩
      | v j =>
        obtain ⟨l,t,m⟩ := g.converts (i:=i) (p:=j) k
        exact ⟨_,t,m⟩
  intro i _ r
  simp only [lights,mem_filter,mem_univ,true_and,not_or,not_not,not_exists] at r
  exact r

def unify (a : A) (x : Idx A I) : Idx A I :=
  Sum.elim (fun _ => src a) Lane.pos (ofLex x)

@[simp] theorem unify_src : unify a₀ (src (I:=I) b₀) = src a₀ := rfl
@[simp] theorem unify_pos : unify a₀ (Lane.pos i) = Lane.pos i := rfl

theorem Program.paint (g : Program h B s l C v z L J T π H)
    (e : ∀ b, a₀ ≤ b) (ρ : I → K) :
    Paint (view (symbols (feed π J H)) (wide A ρ)) (lights (feed π J H)) univ (unify a₀) := by
  refine ⟨g.base ρ,?_,?_,?_⟩
  · intro x
    induction x using Lane.cases with
    | u b => intro; exact mem_roots.mpr ⟨light_src,rfl⟩
    | v i => exact fun y => mem_roots.mpr ⟨y,rfl⟩
  · intro x
    induction x using Lane.cases with
    | u b => intro;exact Sum.Lex.inl_le_inl_iff.mpr (e b)
    | v i => intro;exact le_rfl
  intro x
  induction x using Lane.cases <;> intro <;> exact Ratio.refl _ _

end Queue

end
end FastLDMI.Arms.TJ
