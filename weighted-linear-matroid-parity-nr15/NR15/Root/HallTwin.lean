import NR15.Root.HallWall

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

def Separated (e : ℕ → Role I F) (P : Finset ℕ) :=
  ∀ i ∈ P, ∀ j ∈ P, i ≠ j → Disjoint (e i).area (e j).area

theorem twins (y : (e i).area = (e j).area) (w : out e i = out e j) :
    Tilt.Twin V (logical K e v) (terminal K e l) (terminal K e m) i j := by
  refine ⟨fun k _ => ?_,by rw [terminal,terminal,w],by rw [terminal,terminal,w]⟩
  simp only [logical,Tilt.col,patchRow,y,w]

theorem Role.Valid.link {o' : Role I F} (a : Valid K h ρ o) (b : Valid K h ρ o')
    (eq : o.region = o'.region) :
    o.area = o'.area ∧ (o.pin = o'.pin ∨ o.input = o'.input) := by
  cases o <;> cases o' <;> simp only [region] at eq
  all_goals first | exact False.elim a | exact False.elim b | skip
  all_goals cases eq
  all_goals first | exact ⟨rfl,Or.inl rfl⟩ | exact ⟨rfl,Or.inr rfl⟩

theorem File.separated (d : File K h ρ S U R V e) (s : P ⊆ R)
    (z : Pair V (logical K e (incoming e)) (terminal K e l) (terminal K e m) P) :
    Separated e P := by
  intro i p j q n
  rcases d.split _ (s p) _ (s q) n with t|⟨a,b,t⟩
  · exact t
  obtain ⟨g,y|y⟩ := (d.valid _ a).link (d.valid _ b) t
  · exact False.elim (n ((twins g y).unique z p q))
  refine False.elim (n (Relay.distinct_col z (mem_inter.mpr ⟨p,a⟩) (mem_inter.mpr ⟨q,b⟩) ?_))
  intro k _
  simp only [logical,Tilt.col,incoming,patchRow,y,g]

end NR15.Root.Hall
