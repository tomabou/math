import NR15.Root.HallDelete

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

variable {W W' W₀ : Set (I → F)} {A₀ B₀ : Finset (Cell I F)}

theorem line_space (a : W ⊆ Space K h S f) : extendLine W ⊆ Space K h S f := by
  rintro _ ⟨x,u,r,rfl⟩ g q
  rw [dotProduct_smul,a u _ q,smul_zero]

theorem line_later (a : Later K W S) : Later K (extendLine W) S := by
  rintro _ ⟨x,u,r,rfl⟩ i m
  rw [dotProduct_smul,a _ u _ m,smul_zero]

theorem line_on {b : Section I F} (a : b.Cert K h) (y : x ∈ extendLine b.W) :
    On b.axes x := by
  obtain ⟨x,u,r,rfl⟩ := y
  apply on_scale
  cases b with
  | first => exact u.1
  | second =>
    obtain rfl := Set.mem_singleton_iff.mp u
    exact on_axis (UnitStar.mem a)

theorem less_closed (s : AllOrNone h S) (t : AllOrNone h T) :
    AllOrNone h (S \ T) := by
  intro l m k q
  obtain ⟨a,b⟩ := mem_sdiff.mp m
  exact mem_sdiff.mpr ⟨s _ a _ q,fun w => b (t _ w _ q.symm)⟩

theorem after_cross (w : Alt K) (a : Later K W S)
    (m : x ∈ W) (n : On S y) : Hollow.link K x y = 0 := by
  rw [Hollow.link,w.skew,dot_on (a:=K *ᵥ x) (b:=0) n (fun _ c => a _ m _ c),dotProduct_zero,neg_zero]

theorem reached_closed {L : List (Section I F)}
    (r : Reached K h X f S L T) (s : AllOrNone h S) : AllOrNone h T := by
  induction r with
  | stop => exact s
  | head a _ _ _ _ ih => exact ih (less_closed s a.closed)

end NR15.Root.Hall
