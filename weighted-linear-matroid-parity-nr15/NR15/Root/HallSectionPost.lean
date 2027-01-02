import NR15.Root.HallNext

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

variable (w : Passage K B h k₀ ρ d₀ S U T Z R V e t P)
include w


theorem Passage.block_next : Range (retained T e P V) (current k₀ T e P) := by
  refine ⟨?_,?_,?_⟩
  · intro i p j q k m u y d
    exact (w.old_area p q).mpr (w.block.interval _ (mem_retained.mp p).1 _
      (mem_retained.mp q).1 _ (mem_retained.mp m).1 u y ((w.old_area p m).mp d))
  · intro i p j q X l m a b
    have x := (mem_retained.mp p).1
    have y := (mem_retained.mp q).1
    have c := (w.old_area p q).mp (by rw [a,b])
    obtain ⟨r,d,_⟩ := w.second_post p a
    obtain ⟨_,g,_⟩ := w.second_post q b
    obtain ⟨Q,k,n,v⟩ := Valid_second (w.valid _ x) r
    have z := (w.same_star x v (w.sub y) c).2
    rw [g] at z
    rw [out,v,pin] at d
    subst n
    exact w.block.unique _ x _ y _ _ _ v z
  intro i p
  obtain ⟨m,z|⟨d,_⟩⟩ := mem_retained.mp p
  · rw [weight,current_free z]
    exact w.block.localAt _ m
  rw [weight,w.swap_star p d]
  exact on_axis (w.kept p)

theorem Passage.section_next (p : i ∈ retained T e P V) (q : j ∈ retained T e P V)
    (u : i ≠ j) (a : (e i).area = (e j).area) :
    (current k₀ T e P i).region = (current k₀ T e P j).region := by
  have m := (mem_retained.mp p).1
  have n := (mem_retained.mp q).1
  by_cases f : Free e P i
  · rw [current_free f,current_free (f.keep a)]
    exact ((w.same (w.sub m) (w.sub n) a).resolve_left u).2.2
  have x := ((mem_retained.mp p).2.resolve_left f).1
  have y := ((mem_retained.mp q).2.resolve_left (fun z => f (z.keep a.symm))).1
  have d : reserve k₀ T e i = reserve k₀ T e j := by rw [reserve,reserve,a]
  have g := w.kept q
  rw [← d] at g
  rw [w.swap_star p x,w.swap_star q y,((w.star p x).2.2.2.1.2 _).mp g,d]
  rfl

end NR15.Root.Hall
