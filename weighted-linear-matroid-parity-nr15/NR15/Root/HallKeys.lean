import NR15.Root.HallBeam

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

open Pipe
variable {r₀ : ℕ → ℕ}
variable (w : Passage K B h k₀ ρ d₀ S U T Z R V e t P)
include w

variable (s : Light R V (logical K e (incoming e)) H)
include s
variable {μ : ℕ → ℕ} {Y₀₀ : Columns F}

structure Keys (V H : Finset ℕ) (e : ℕ → Role I F) (r₀ μ : ℕ → ℕ) : Prop where
  fresh : ∀ i ∈ H, r₀ i ≠ i → i ∈ V ∧ (e i).tier = true
  hits : ∀ i ∈ H, ∀ j ∈ H, i ≠ j → r₀ i = r₀ j →
    i ∈ V ∧ (e i).tier = true ∧ (e i).area = (e j).area
  group : ∀ i ∈ V ∩ H, ∀ j ∈ V ∩ H, (e i).tier ≠ true →
    (e i).area = (e j).area → μ i = μ j

variable (q : Keys V H e r₀ μ)
include q

theorem Passage.route_turn :
    Routed P V (rewired T e P V) r₀ μ (redirected K T e P V) := by
  intro i m j p a
  obtain ⟨p₀,z⟩ := w.target m
  have y : j = destination e P V i := by
    by_contra n
    have e := congrFun a j
    rw [redirected,ite_eq_left m,Pi.single_eq_of_ne n,Pi.single_eq_same] at e
    exact neg_ne_zero.mpr (one_ne_zero : (1:F) ≠ 0) e.symm
  rw [← y] at z
  have u := (w.next_socket m p z).1
  have h₀ := s.active w.dag w.best.sub w.best.ok
  have h₁ := h₀ (mem_inter.mp p).1
  have h₂ := (s.turn w.turn h₀).1 m
  exact ⟨by_contra fun n => u (q.fresh _ h₁ n).2,
    q.group _ (mem_inter.mpr ⟨(mem_inter.mp p).2,h₁⟩)
      _ (mem_inter.mpr ⟨w.turn.transit m,h₂⟩) u z.symm⟩

theorem Passage.avoids (a : i ∈ survivors T e P R V ∩ H) (b : j ∈ P) :
    r₀ j ≠ r₀ i := by
  obtain ⟨u,z⟩ := mem_inter.mp a
  intro y
  have h := s.active w.dag w.best.sub w.best.ok b
  obtain ⟨p,t,g⟩ := q.hits _ h _ z (fun q => w.skip u (q ▸ b)) y
  exact (w.saved u).2.1 _ (mem_inter.mpr ⟨b,p⟩) g.symm t

structure Written (P H : Finset ℕ) (r : ℕ → ℕ) (X Y : Columns F) : Prop where
  copy : ∀ i ∈ H, ∀ j ∈ P, Y (r i) (r j) = X i j
  zero : ∀ i ∈ H, ∀ j ∈ P, r j ≠ j → Y (r i) j = 0
  empty : ∀ i ∈ H, r i ≠ i → Vanish (plus r P) (Y i)

theorem Passage.post
    (g : Written P (survivors T e P R V ∩ H) r₀ (echo K e t P) Y₀₀)
    (a : Pipe.Table (survivors T e P R V ∩ H) (retained T e P V ∩ H) r₀
      (Pipe.upper (afterTable B k₀ T e P)) C) :
    Post H V r₀ P (redirected K T e P V) (survivors T e P R V ∩ H)
      (retained T e P V ∩ H) (afterTable B k₀ T e P) C (echo K e t P) Y₀₀ :=
  ⟨inter_subset_right,fun _ m => (mem_retained.mp (mem_inter.mp m).1).1,a,
    fun _ m _ n => w.entry (mem_inter.mp n).1 (mem_inter.mp m).1,
    fun _ m => ⟨fun _ n => w.avoids s q m n,g.copy _ m,g.zero _ m⟩,g.empty⟩

end NR15.Root.Hall
