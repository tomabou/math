import NR15.Root.HallRelease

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


def redirected (K : Matrix I I F) (T : Finset I) (e : ℕ → Role I F)
    (P V : Finset ℕ) : Columns F :=
  fun i => if i ∈ rewired T e P V then Pi.single (destination e P V i) (-1) else
    logical K e (incoming e) i


variable (w : Passage K B h k₀ ρ d₀ S U T Z R V e t P)
include w


theorem Passage.skipped (p : i ∈ retained T e P V) : i ∉ P := by
  obtain ⟨m,y|⟨d,z⟩⟩ := mem_retained.mp p
  · exact fun q => w.toFile.distinct (w.sub m) (w.sub m) (y _ q) rfl
  intro q
  refine disjoint_left.mp w.route.separate ?_ z
  have a := mem_inter.mpr ⟨q,m⟩
  apply mem_biUnion.mpr
  refine ⟨_,a,?_⟩
  rw [w.picked.same _ a d]
  by_contra r
  have t := (w.ends (w.sub m)).on _ r
  simp [axis] at t

theorem Passage.skip (p : i ∈ survivors T e P R V) : i ∉ P := by
  rcases mem_union.mp p with m|m
  · exact (mem_sdiff.mp m).2
  exact w.skipped m

theorem Passage.turn :
    Tilt.Turn R V (logical K e (incoming e)) (redirected K T e P V)
      P (rewired T e P V) (fun _ => 0) := by
  refine ⟨disjoint_left.mpr (fun _ p q => w.skipped (mem_rewired.mp q).1 p),
    fun _ m => (mem_retained.mp (mem_rewired.mp m).1).1,
    fun _ m => ite_eq_right m,?_⟩
  intro i p
  obtain ⟨m,d⟩ := w.target p
  obtain ⟨_,s,f,_⟩ := w.next_socket p m d
  refine ⟨_,m,s,rfl,?_,ite_eq_left p⟩
  intro k _
  rw [logical,logical,Tilt.col,Tilt.col,f,patchRow,patchRow,d]

theorem Passage.motion (s : Light R V (logical K e (incoming e)) H) :
    motion K R V e t P (rewired T e P V) (redirected K T e P V) :=
  light_pivot w.sub w.dag w.order s w.turn w.best

end NR15.Root.Hall
