import NR15.Root.HallStay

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


theorem Passage.free_valid (m : i ∈ V) (a : Free e P i) :
    (e i).Valid B k₀ ρ := by
  have z := w.valid _ m
  have y := (w.free_state m a).2
  by_cases u : (e i).tier = true
  · have d := w.same_first m a u
    obtain ⟨X,l,f,L,u,N,p⟩ := unpack u
    rw [p] at d z y ⊢
    exact ⟨⟨y,z.1.2.1,d.fill z.1.2.2⟩,d.normal z.2⟩
  have b := (w.free_station m a).2
  obtain ⟨X,l,p,t⟩ := Valid_second z u
  rw [t,area] at y b
  rw [t] at z ⊢
  have e : k₀ l = l := (b _ z.1.mem).trans z.1.1
  exact ⟨⟨e,fun j => ⟨fun r => (b _ r).trans ((z.1.2 _).mp r),
    fun r => y _ z.1.mem _ (r.trans e.symm)⟩⟩,z.2⟩

theorem Passage.same_star (p : i ∈ V) (q : e i = .second Q l m)
    (r : j ∈ R) (u : (e i).area = (e j).area) :
    j ∈ V ∧ e j = .second Q l (out e j) := by
  rcases w.same (w.sub p) r u with rfl|⟨_,v,d⟩
  · exact ⟨p,by rw [out,q]; rfl⟩
  refine ⟨v,?_⟩
  rw [q] at d
  cases s : e j <;> rw [s,region,region] at d
  all_goals first | contradiction | cases d; rw [out,s]; rfl

theorem Passage.spawn (m : i ∈ V) (a : ¬Free e P i) :
    ∃ j ∈ P ∩ V, (e i).area = (e j).area := by
  unfold Free at a
  push Not at a
  obtain ⟨j,p,x⟩ := a
  have r := (w.equalArea (w.sub m) (w.best.sub p)).resolve_left x
  refine ⟨_,mem_inter.mpr ⟨p,?_⟩,r⟩
  rcases w.same (w.sub m) (w.best.sub p) r with rfl|v
  · exact m
  exact v.2.1

theorem Passage.retain_safe (p : i ∈ retained T e P V) : Safe e P V i := by
  obtain ⟨m,y|⟨d,_⟩⟩ := mem_retained.mp p
  · exact w.free_safe (w.sub m) y
  intro j q b
  obtain ⟨T,l,n,t⟩ := Valid_second (w.valid _ m) d
  rw [(w.same_star m t (w.best.sub (mem_inter.mp q).1) b).2]
  exact Bool.false_ne_true

theorem Passage.kept_area (p : i ∈ retained T e P V) :
    (current k₀ T e P i).area = reserve k₀ T e i := by
  rw [current]
  split
  next a => exact (w.free_station (mem_retained.mp p).1 a).1.symm
  rfl

end NR15.Root.Hall
