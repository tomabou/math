import NR15.Root.HallClass

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Hall
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
variable {I F : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {K B : Matrix I I F} {P V R : Finset ℕ} {A C : Columns F} {a b c d : Col F}
    {v : ℕ → I → F} {Y : ℕ → Finset I} {t : Bool → I}
    {S T U Q X Z : Finset I} {i j k : ℕ} {l m r : I} {α β : Bool}
    {x y z g f : I → F} {h : I → I} {ρ : I → ℕ}
    {L M N : Flag.Sequence I F} {u : Flag.Note I F}

variable {o : Role I F} {e : ℕ → Role I F}
open Role

variable {E J D H : Finset ℕ}

variable {k₀ d₀ : I → I} {i₀ j₀ p₀ q₀ : I} {S₀ T₀ U₀ X₀ Y₀ : Finset I}

variable (w : Morph K B h k₀ ρ d₀ S X T)
include w

theorem Morph.carry_sub : carry k₀ T Q ⊆ T := by
  intro i m
  obtain ⟨j,t,_,_,rfl|rfl⟩ := mem_carry.mp m
  · exact w.after.hub t
  exact t

theorem Morph.in_carry (s : AllOrNone h Q) (p : i₀ ∈ T) (n : i₀ ≠ k₀ i₀) :
    i₀ ∈ carry k₀ T Q ↔ i₀ ∈ Q := by
  refine ⟨?_,fun m => mem_carry.mpr ⟨_,p,m,n,.inr rfl⟩⟩
  intro m
  obtain ⟨j,_,q,_,rfl|rfl⟩ := mem_carry.mp m
  · exact False.elim (n (w.after.idem _).symm)
  exact q

theorem Morph.carry_closed (s : AllOrNone h Q) : AllOrNone k₀ (carry k₀ T Q) := by
  intro i t j e
  obtain ⟨l,m,u,a,y⟩ := mem_carry.mp t
  have p : k₀ j = k₀ l := e.trans (by rcases y with rfl|rfl; exact w.after.idem _; rfl)
  by_cases q : j = k₀ j
  · exact mem_carry.mpr ⟨_,m,u,a,.inl (q.trans p)⟩
  have v := w.after.all _ m _ p
  exact (w.in_carry s v q).mpr (s _ u _ ((w.class_of v q m a).mp p))

theorem Morph.carry_apart (s : AllOrNone h Q) (d : Disjoint Q Z) :
    Disjoint (carry k₀ T Q) (carry k₀ T Z) := by
  refine disjoint_left.mpr ?_
  intro i m n
  obtain ⟨j,v,t,c,r⟩ := mem_carry.mp n
  have y : k₀ j = k₀ i := by rcases r with rfl|rfl; exact (w.after.idem _).symm; rfl
  exact disjoint_left.mp d ((w.in_carry s v c).mp (w.carry_closed s _ m _ y)) t

theorem Morph.stationary (s : AllOrNone h Q) (c : Q ⊆ S) (d : Disjoint Q X) :
    carry k₀ T Q = Q ∧ ∀ l ∈ Q, k₀ l = h l := by
  have a (l) (m : l ∈ Q) := w.still l (c m) (disjoint_left.mp d (s _ m _ (w.before.idem _)))
  refine ⟨?_,fun _ m => (a _ m).2⟩
  ext i
  constructor
  · intro m
    obtain ⟨j,_,q,_,rfl|rfl⟩ := mem_carry.mp m
    · rw [(a _ q).2]; exact s _ q _ (w.before.idem _)
    exact q
  intro m
  obtain ⟨j,v,n⟩ := w.before.arms _ (c m)
  have z := s _ m _ v
  by_cases b : i = h i
  · exact mem_carry.mpr ⟨_,(a _ z).1,z,by rw [(a _ z).2,v]; exact n,
      .inl (b.trans ((a _ z).2.trans v).symm)⟩
  exact mem_carry.mpr ⟨_,(a _ m).1,m,by rw [(a _ m).2]; exact b,.inr rfl⟩

end NR15.Root.Hall
