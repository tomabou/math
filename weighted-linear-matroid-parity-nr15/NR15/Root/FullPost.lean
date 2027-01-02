import NR15.Root.Post

/-! Two-probe transfer through a rank-one interface. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Flag
open NR53 NR53.Skew Matrix Finset Schur
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {h : I → I}
  
  {S T Q U : Finset I}


variable {ρ : I → ℕ}
  {f g c d a b x y z w p q : I → F} {r s t : F} {i j : I}

variable {L M D : List (Gate I F)}


variable {A B : Cards I (Gate I F)} {R R' : Real I (Gate I F)}
    {Uₚ Vₚ : Cards I (PathList I F)} {Rₚ Dₚ : Real I (PathList I F)}


def Filled (K : Matrix I I F) (h : I → I) (S : Finset I) (c : I → F) :=
  ∀ g, (∀ X, Live h S X → ¬Hit K X c g) → ∀ x ∈ slice S c, g ⬝ᵥ x = 0

def Normal (K : Matrix I I F) (h : I → I) (S : Finset I) (c : I → F)
    (ρ : I → ℕ) (A : Sequence I F) :=
  Ordered h ρ (Realizes K h S c) A

variable {E : Sequence I F}

theorem Normal.complete (w : DNS.Spine.Stars K h) (d : Normal K h S c ρ E) :
    Lost g E ↔ ∀ X, Live h S X → ¬Hit K X c g := by
  constructor
  · exact fun p X m t => (show Ordered h ρ (Realizes K h S c) E from d).skip _ p _ ((won_iff w).mpr ⟨m,t⟩)
  intro p
  by_contra y
  let test := fun x => g ⬝ᵥ x ≠ 0
  have z : Score test := ⟨g,fun _ => Iff.rfl⟩
  obtain ⟨H,v,j⟩ := first_signal (p:=test) (A:=E) (mt (score_iff (p:=test)
    (f:=g) (fun _ => Iff.rfl)).mp y)
  obtain ⟨m,t⟩ := Won.hit (Ordered.real d |>.found test z H v j)
  exact p _ m t

theorem Normal.first (w : DNS.Spine.Stars K h) (d : Normal K h S c ρ E)
    (l : Filled K h S c) (p : I → F) :
    First K S c p (traces K (E.map (rename (frame p)))) := by
  have z (b) (a : ∀ X, Live h S X → ¬Hit K X c b) := (d.complete w).mpr a
  constructor
  · intro v m
    obtain ⟨u,q,rfl⟩ := List.mem_map.mp m
    obtain ⟨a,j,rfl⟩ := List.mem_map.mp q
    refine ⟨⟨?_,?_⟩,rfl⟩
    · intro i n
      have y := z (axis F i) (by
        intro X g t
        obtain ⟨x,r,m⟩ := t.ray (flat_choice w g.2.1 g.2.2)
        rw [axis_dot] at m
        exact m (r.rad.1 _ (fun u => n (g.1 u)))) a j
      rw [axis_dot] at y
      exact y
    exact z c (fun X g t => by
      obtain ⟨_,r,m⟩ := t.ray (flat_choice w g.2.1 g.2.2)
      exact m r.orth) _ j
  intro b a
  exact l b ((d.complete w).mp fun v m => a _ (List.mem_map.mpr
    ⟨_,List.mem_map.mpr ⟨_,m,rfl⟩,rfl⟩))

theorem through (l : ∀ Q x, R Q x → Live h S Q)
    (v : ∀ X, Live h S X → ∀ Y, Live h T Y → ∀ f g,
      Hit K (X ∪ Y) f g ↔ ∃ a, R X a ∧ Hit K Y (emits K a.2) (row f g a.1)) :
    Through K h S T (passes K R) := by
  intro X u p Y y f g
  constructor
  · intro t
    rcases X.eq_empty_or_nonempty with rfl|n
    · rw [empty_union] at t
      exact ⟨[],.inr ⟨rfl,rfl⟩,t⟩
    obtain ⟨a,b,c⟩ := (v _ ⟨u,p,n⟩ _ y _ _).mp t
    exact ⟨transit K a,.inl ⟨a,b,rfl⟩,c⟩
  rintro ⟨_,(⟨a,b,rfl⟩|⟨rfl,rfl⟩),z⟩
  · exact (v _ (l _ _ b) _ y _ _).mpr ⟨a,b,z⟩
  simpa [skip,visit] using z

theorem Normal.full (w : DNS.Spine.Stars K h) (d : Normal K h S c ρ E)
    (l : Filled K h S c) (o : End S c p) (m : S.Nonempty)
    (a : DNS.AllOrNone h S) (b : Disjoint S T) (r : Later K (slice S c) T) :
    Post K h ρ S T (ren (frame p) (Realizes K h S c)) (E.map (rename (frame p)))
      (slice S c) := by
  have j := Offers.point d p
  have g := d.first w l p
  refine ⟨a,j,through j.legal ?_,
    fun _ u _ v => .inr ((g.1 _ u).2.trans (g.1 _ v).2.symm),g.group o w a m,r⟩
  intro X x Y y f g
  rw [o.through_group w.form (T:=Y) (fun _ d i t => r _ d _ (y.1 t)) (b.mono_right y.1)
    x.1 (flat_choice w x.2.1 x.2.2) (flat_choice w y.2.1 y.2.2)]
  constructor
  · rintro ⟨z,q,n⟩
    exact ⟨frame p z,⟨z,⟨x,q⟩,rfl⟩,n⟩
  rintro ⟨_,⟨z,q,rfl⟩,n⟩
  exact ⟨z,q.2,n⟩

end NR15.Root.Flag
