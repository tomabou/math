import NR15.Root.HallRole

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

theorem complete (w : Yard K h S) (d : Normal K h S f ρ L) :
    Lost g L ↔ ∀ X, Live h S X → ¬Hit K X f g := by
  constructor
  · exact fun p X m t => Flag.Ordered.skip d _ p _ ((w.win (Subset.refl S)).mpr ⟨m,t⟩)
  intro p
  by_contra y
  let test := fun x => g ⬝ᵥ x ≠ 0
  have z : Score test := ⟨g,fun _ => Iff.rfl⟩
  obtain ⟨H,v,j⟩ := first_signal (p:=test) (A:=L) (mt (score_iff (p:=test)
    (f:=g) (fun _ => Iff.rfl)).mp y)
  obtain ⟨m,t⟩ := Won.hit (Flag.Ordered.real d |>.found test z H v j)
  exact p _ m t

theorem Role.Valid.cert (s : Valid K h ρ o) : Section.Cert K h o.region := by
  cases o with
  | source => exact False.elim s
  | first => exact s.1
  | second => exact s.1

theorem Role.Valid.closed (s : Valid K h ρ o) : AllOrNone h o.area := by
  have d := s.cert.closed
  cases o <;> exact d

theorem Role.Valid.endAt (s : Valid K h ρ o) :
    End o.zone o.control (axis F o.pin) := by
  cases o with
  | source => exact False.elim s
  | first => exact s.1.2.1
  | second =>
    refine ⟨on_axis (by simp [zone,pin]),?_⟩
    simp [control,pin,axis]

theorem Role.Valid.contained (s : Valid K h ρ o) : o.zone ⊆ o.area := by
  cases o with
  | source => exact False.elim s
  | first => exact Subset.refl _
  | second => exact insert_subset (UnitStar.mem s.1) (singleton_subset_iff.mpr s.2.1)

theorem Role.Valid.sees (s : Valid K h ρ o) (a : Yard K h S) (sm : o.area ⊆ S) :
    Unseen o.zone o.control o.input := by
  cases o with
  | source => exact False.elim s
  | first T l f L u N =>
    have d := a.sub sm s.closed
    apply d.ambient
    intro g p
    exact (complete d s.2).mpr p u (List.mem_append.mpr (.inr List.mem_cons_self))
  | second T l m =>
    refine ⟨on_axis (mem_insert_self ..),?_⟩
    change axis F m ⬝ᵥ axis F l = 0
    rw [axis_dot]
    exact Pi.single_eq_of_ne s.2.2 _

end NR15.Root.Hall
