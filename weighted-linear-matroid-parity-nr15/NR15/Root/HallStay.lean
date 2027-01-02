import NR15.Root.HallReturn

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


def stays (T : Finset I) (e : ℕ → Role I F) (P : Finset ℕ) (i : ℕ) :=
  Free e P i ∨ (e i).tier ≠ true ∧ out e i ∈ T

open scoped Classical in
def retained (T : Finset I) (e : ℕ → Role I F) (P V : Finset ℕ) :=
  V.filter (stays T e P)

def survivors (T : Finset I) (e : ℕ → Role I F) (P R V : Finset ℕ) :=
  ((R \ V) \ P) ∪ retained T e P V

def current (k : I → I) (T : Finset I) (e : ℕ → Role I F) (P : Finset ℕ) (i : ℕ) :
    Role I F := by
  classical
  exact if Free e P i then e i else .second (reserve k T e i) (k (out e i)) (out e i)

theorem mem_retained : i ∈ retained T e P V ↔ i ∈ V ∧ stays T e P i := by
  classical
  exact mem_filter

theorem current_free (a : Free e P i) : current k₀ T e P i = e i := by
  simp [current,a]

theorem current_out : out (current k₀ T e P) i = out e i := by
  rw [out,current]
  split <;> rfl


variable (w : Passage K B h k₀ ρ d₀ S U T Z R V e t P)
include w


theorem Passage.free_apart (a : Free e P i) : Disjoint (e i).area (pieces P V e) := by
  refine disjoint_left.mpr ?_
  intro l p q
  obtain ⟨j,r,t⟩ := mem_biUnion.mp q
  have z := (mem_inter.mp r).1
  exact disjoint_left.mp (a _ z) p (w.contains (w.best.sub z) (w.selection.sub _ z t))

theorem Passage.free_station (m : i ∈ V) (a : Free e P i) :
    reserve k₀ T e i = (e i).area ∧ ∀ l ∈ (e i).area, k₀ l = h l :=
  w.route.stationary (w.valid _ m).closed (w.bounded _ m) (w.free_apart a)

theorem Passage.free_state (m : i ∈ V) (a : Free e P i) :
    Yard B h (e i).area ∧ AllOrNone k₀ (e i).area :=
  w.route.before_carry (w.valid _ m).closed (w.bounded _ m) (w.free_apart a)

theorem Passage.free_in (m : i ∈ V) (a : Free e P i) : (e i).area ⊆ Z :=
  (w.free_station m a).1 ▸ (w.stock m).trans w.support

theorem Passage.same_first (m : i ∈ V) (a : Free e P i) (d : (e i).tier = true) :
    Same K h B k₀ (e i).area := by
  refine ⟨w.yard.idem,w.route.after.idem,fun _ t => ((w.free_station m a).2 _ t).symm,?_⟩
  intro X p l t k u
  have z := w.hold_first m a d w.flush (w.free_in m a) (w.free_state m a).1.fresh
    (on_axis (p.1 t)) (on_axis (p.1 u))
  rwa [Hollow.link,Hollow.link,axis_dot,axis_dot,mulVec,dot_axis,mulVec,dot_axis,eq_comm] at z

end NR15.Root.Hall
