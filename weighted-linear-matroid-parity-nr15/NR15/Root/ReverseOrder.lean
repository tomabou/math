import NR15.Root.Target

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


def Denied (K : Matrix I I F) (h : I → I) (f g : I → F) (T : Finset I) :=
  ∀ X, Path.Choice h id X → (X ∩ T).Nonempty → ¬Hit K X f g

def Top (K : Matrix I I F) (h : I → I) (ρ : I → ℕ) (f g : I → F) (X : Finset I) :=
  Path.Choice h id X ∧ X.Nonempty ∧ Hit K X f g ∧
  ∀ Y, Path.Choice h id Y → Weak h ρ X Y → Hit K Y f g → X = Y

structure Readout (K : Matrix I I F) (h : I → I) (ρ : I → ℕ) (f : I → F) (T : Finset I)
    (A : Cards I (Gate I F)) : Prop where
  skip : ∀ g, Fail (test f g) A → Denied K h f g T
  win : ∀ g H v, Flagged (test f g) A H v → Top K h ρ f g v.2

variable {W : Set (I → F)}

theorem weak_hits {X Y : Finset I} (q : DNS.AllOrNone h S) (l : Weak h ρ X Y)
    (m : (X ∩ S).Nonempty) : (Y ∩ S).Nonempty := by
  obtain ⟨i,u⟩ := m
  obtain ⟨b,k⟩ := mem_inter.mp u
  rcases l i b with n|⟨j,d,e,_⟩
  · exact ⟨i,mem_inter.mpr ⟨n,k⟩⟩
  exact ⟨j,mem_inter.mpr ⟨d,q _ k _ e⟩⟩

theorem Denied.subset (a : Denied K h f g U)
    (d : S ∪ T ∪ U = univ) (x : Path.Choice h id Q) (m : Hit K Q f g) :
    Q ⊆ S ∪ T := by
  intro i e
  have c := mem_union.mp (show i ∈ S ∪ T ∪ U from d.symm ▸ mem_univ _)
  exact c.resolve_right (fun t => a Q x ⟨i,mem_inter.mpr ⟨e,t⟩⟩ m)

theorem read_zero (K : Matrix I I F) (h : I → I) (ρ : I → ℕ) (f : I → F) :
    Readout K h ρ f ∅ [] := by
  constructor
  · simp [Denied]
  rintro _ _ _ ⟨⟨_,e⟩,_⟩
  simp at e

theorem Readout.next (v : Readout K h ρ f U B)
    (a : Front K h ρ S (T ∪ U) Rₚ Uₚ L)
    (b : Post K h ρ T U R A W) (d : S ∪ T ∪ U = univ)
    (q : ∀ g, Denied K h f g U → Ready K h T R Rₚ f g) :
    Readout K h ρ f (T ∪ U) (B ++ zip fold Uₚ A) := by
  constructor
  · intro g m X l n x
    have u := v.skip g (fail_app m).1
    have r := u.subset d l x
    obtain ⟨i,t⟩ := n
    obtain ⟨p,e⟩ := mem_inter.mp t
    rcases mem_union.mp e with w|w
    · exact a.loss b (q g u) (fail_app m).2 X ⟨r,l,i,mem_inter.mpr ⟨p,w⟩⟩ x
    exact u _ l ⟨i,mem_inter.mpr ⟨p,w⟩⟩ x
  intro g H y m
  rcases split_flag m with z|⟨P,_,l,z⟩
  · exact v.win g _ _ z
  have u := v.skip _ l
  obtain ⟨e,j,c⟩ := a.win b (q g u) z
  refine ⟨e.2.1,e.2.2.mono inter_subset_left,j,?_⟩
  intro X t w n
  exact (c X ⟨u.subset d t n,t,weak_hits b.closed w e.2.2⟩ w n).symm

def deliver (f : I → F) (w : Gate I F) := row w.1 w.2 f

theorem delivered (f g : I → F) (v : Gate I F) :
    g ⬝ᵥ deliver f v = det f g v.1 v.2 := by
  rw [dotProduct_comm,deliver,eval,mirror]

theorem Readout.normal (u : Readout K h ρ f univ A) (s : DNS.Spine.Stars K h) :
    Normal K h univ f ρ (A.map (rename (deliver f))) := by
  have lift (g : I → F) (H : Sequence I F) (v : Note I F)
      (p : Flagged (fun z => g ⬝ᵥ z ≠ 0) (A.map (rename (deliver f))) H v) :
      Top K h ρ f g v.2 := by
    obtain ⟨L,w,e,_,rfl⟩ := flag_map p
    have j : (fun z => g ⬝ᵥ z ≠ 0) ∘ deliver f = test f g := by
      ext v; simp [test,delivered]
    rw [j] at e
    exact u.win _ _ _ e
  refine ⟨?_,?_,?_⟩
  · intro g m X y
    have t : Fail (test f g) A := fun w n b =>
      b (by rw [← delivered]; exact m _ (List.mem_map.mpr ⟨w,n,rfl⟩))
    obtain ⟨a,p⟩ := y.hit
    exact u.skip _ t X a.2.1 (by rw [inter_univ]; exact a.2.2) p
  · intro H v D e g l q
    obtain ⟨c,m,h,_⟩ := lift g H v ⟨⟨D,e⟩,
      fun z w b => b (l _ w),q⟩
    exact (won_iff s).mpr ⟨⟨subset_univ _,c,m⟩,h⟩
  intro H v D e g l q X t w
  obtain ⟨_,_,_,k⟩ := lift g H v ⟨⟨D,e⟩,fun z w b => b (l _ w),q⟩
  exact (k _ w.hit.1.2.1 t w.hit.2).symm

end NR15.Root.Flag
