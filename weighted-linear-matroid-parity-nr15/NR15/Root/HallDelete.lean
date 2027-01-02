import NR15.Root.HallUnion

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

theorem Covered.empty (a : Covered K h T W) (d : Yard K h S)
    (s : T ⊆ S) (u : AllOrNone h T) (p : Q ⊆ S ∪ U)
    (r : Path.Choice h id (Q ∩ S))
    (m : ∀ l ∈ S \ T ∪ U, ∀ x ∈ W, (K *ᵥ x) l = 0)
    (n : Nonsingular K Q) : Disjoint Q T := by
  have c := restrict_choice u r
  rw [inter_assoc,inter_eq_right.mpr s] at c
  by_contra z
  obtain ⟨D,t⟩ := a _ inter_subset_right c
  refine d.fresh _ ⟨inter_subset_right.trans s,c,not_disjoint_iff_nonempty_inter.mp z⟩
    (t.deleted d.form inter_subset_left ?_ n)
  intro l j v
  refine m l ?_
  rcases mem_union.mp (p j) with y|y
  · exact mem_union_left _ (mem_sdiff.mpr ⟨y,fun t => v (mem_inter.mpr ⟨j,t⟩)⟩)
  exact mem_union_right _ y

theorem unseen_pair (a : Unseen {l,m} (axis F m) x) : x = x l • axis F l := by
  have u := a.2
  rw [axis_dot] at u
  apply Bay.singleton
  intro i n
  by_cases e : i = m
  · rwa [e]
  exact a.1 _ (by simpa [e] using n)

def extendLine (W : Set (I → F)) : Set (I → F) :=
  {x | ∃ y ∈ W, ∃ t : F, x = t • y}

theorem covered_part {a : Section I F} (u : a.Cert K h) (w : Yard K h a.axes) :
    Covered K h a.axes (extendLine a.W) := by
  intro X m q
  rcases X.eq_empty_or_nonempty with rfl|n
  · exact ⟨_,pane_nil⟩
  have z := w.flat ⟨m,q,n⟩
  cases a with
  | first T l g =>
    exact ⟨_,pane_one (f:=g) z (fun y p => ⟨y,⟨p.1.mono m,p.2⟩,1,(one_smul F y).symm⟩)⟩
  | second T l =>
    have y : X ∩ T = X := inter_eq_left.mpr m
    obtain ⟨k,_,_,u⟩ := UnitStar.subset u q (y.symm ▸ n)
    rw [y] at u
    refine ⟨_,pane_one (f:=axis F k) z ?_⟩
    intro x b
    rw [u] at b
    exact ⟨axis F l,Set.mem_singleton _,_,unseen_pair b⟩

end NR15.Root.Hall
