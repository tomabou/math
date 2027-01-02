import NR15.Root.HallSurvive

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


open scoped Classical in
def rewired (T : Finset I) (e : ℕ → Role I F) (P V : Finset ℕ) :=
  (retained T e P V).filter (fun i => ¬Free e P i)

theorem mem_rewired : i ∈ rewired T e P V ↔ i ∈ retained T e P V ∧ ¬Free e P i := by
  classical
  exact mem_filter

def destination (e : ℕ → Role I F) (P V : Finset ℕ) (i : ℕ) : ℕ := by
  classical
  exact if y : ∃ j ∈ P ∩ V, (e i).area = (e j).area then y.choose else 0


variable (w : Passage K B h k₀ ρ d₀ S U T Z R V e t P)
include w


theorem Passage.target (p : i ∈ rewired T e P V) :
    destination e P V i ∈ P ∩ V ∧ (e i).area = (e (destination e P V i)).area := by
  obtain ⟨m,d⟩ := mem_rewired.mp p
  have y := w.spawn (mem_retained.mp m).1 d
  rw [destination,dite_eq_left y]
  exact y.choose_spec

theorem Passage.next_socket (p : i ∈ rewired T e P V)
    (u : j ∈ P ∩ V) (a : (e i).area = (e j).area) :
    (e j).tier ≠ true ∧ j < i ∧ incoming e j = incoming e i ∧
      k₀ (out e i) = d₀ (out e j) ∧ Socket K (k₀ (out e i)) (out e j) ∧ k₀ (out e i) ∉ S := by
  obtain ⟨g,n⟩ := mem_rewired.mp p
  obtain ⟨m,q⟩ := mem_retained.mp g
  have d := (q.resolve_left n).1
  have r := (mem_inter.mp u).2
  have y := w.retain_safe g _ u a
  obtain ⟨X,l,k,t⟩ := Valid_second (w.valid _ m) d
  have z := (w.same_star m t (w.sub r) a).2
  have v := w.valid _ r
  rw [z] at v
  have b : out e j ∈ pieces P V e := by
    apply mem_biUnion.mpr
    refine ⟨_,u,?_⟩
    rw [w.picked.same _ u y,domain,z]
    exact mem_insert_of_mem (mem_singleton_self _)
  have o : out e j ≠ h (out e j) := by
    rw [(v.1.2 _).mp v.2.1]; exact v.2.2
  have f := w.star g d
  have h₀ := (f.1.2 _).mp (show out e j ∈ (e i).area by rw [a]; exact w.atPin (w.sub r))
  obtain ⟨lt,eq⟩ := w.route.upper_arm f.2.1 f.2.2.1 b o h₀.symm
  obtain ⟨b₀,s⟩ := w.route.fork _ b o
  refine ⟨y,?_,by rw [incoming,incoming,z,t]; rfl,eq,eq.symm ▸ b₀,eq.symm ▸ s⟩
  have x := w.valid _ m
  rw [t] at x
  obtain ⟨f,c,v,le,_⟩ := w.second _ r _ _ _ z _ x.2.1 x.2.2
  rw [out,out,t,pin] at lt
  exact (w.block.unique _ c _ m _ _ _ v t) ▸ le lt

end NR15.Root.Hall
