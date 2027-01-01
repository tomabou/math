import FastLDMI.Platter.Advance
import FastLDMI.Pulse.Task

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Platter
open Global Global.Finder Polar Bundle Arms Arbor Scaling Small Pulse Redo
noncomputable section
set_option synthInstance.maxSize 1800
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {P : Input V K} {L A : Matrix V V K} {x : Bed V K} {X : Store V K}
    {m : V → V} {h i j : V} {H D : Finset V}
    {Y Y₀ W : Badge.Info V K} {z : V → Spoke.Cell V K}
    {N M R γ b c t n f g w a₀ : ℕ} {ε : ℝ} {useTies : Bool}
    {p : MM.Bank} {q : Arithmetic ε} {r : V ≃ Fin n}
    {e : Fin b → V} {idx : V → Fin b} {v : Axis V} {l : List V}
variable {y y' : State V K} {a : Record (Fin b) K}

/-- Component procedures of all admissible lengths. An out-of-domain
procedure is never entered on a certified input. -/
structure Desk (V K : Type) where
  process : ∀ b, Tied.Process V K b
  det : ∀ b, (process b).Deterministic

def Handles (d : Desk V K) (u : Bool) (N t c : ℕ) :=
  u = true → ∀ b, b ≤ Plate.cutoff N → b ≤ Fintype.card V →
    Tied.Verified (d.process b) N t c

def plain (V K : Type) : Desk V K where
  process _ _ _ _ := False
  det _ := fun h => h.elim

theorem available (a : ∀ b, b ≤ Plate.cutoff N → b ≤ Fintype.card V →
    ∃ p : Tied.Process V K b, Tied.Verified p N t c) :
    ∃ d : Desk V K, Handles d true N t c := by
  have z (b) : ∃ p : Tied.Process V K b, p.Deterministic ∧
      (b ≤ Plate.cutoff N → b ≤ Fintype.card V → Tied.Verified p N t c) := by
    by_cases q : b ≤ Plate.cutoff N ∧ b ≤ Fintype.card V
    · obtain ⟨p,l⟩ := a b q.1 q.2
      exact ⟨p,l.det,fun _ _ => l⟩
    exact ⟨(plain V K).process b,(plain V K).det b,fun l r => (q ⟨l,r⟩).elim⟩
  choose p d v using z
  exact ⟨⟨p,d⟩,fun _ => v⟩

/-- Data that fix all subroutines of the root computation. -/
structure Plan (ε : ℝ) (V K : Type) where
  axis : Axis V
  N : ℕ
  ties : Bool
  desk : Desk V K
  q : Arithmetic ε
  menu : MM.Bank

structure Design (d : Plan ε V K) (M f t c : ℕ) : Prop where
  budget : M^2 ≤ 4*d.N
  positive : 0 < M
  room : Fintype.card V + 2 ≤ d.N
  product : Grid.Program d.menu d.N f
  localSolver : Handles d.desk d.ties d.N t c

structure Scene (d : Plan ε V K) (M γ f t c g w : ℕ) (P : Input V K) (X : Store V K)
    (L : Matrix V V K) (Y₀ : Badge.Info V K) (z : V → Spoke.Cell V K) : Prop
    extends Design d M f t c where
  alt : Alt P.mat
  honest : Honest P
  forest : Forest P All X L
  ready : Badge.Ready P All X.toBed L Y₀
  range : Spoke.Range γ ((largeLimit d.N+1)*M) univ X.m Y₀ z
  scale : g ≤ w^2
  width : 0 < w

namespace Plan
variable (d : Plan ε V K)
def high (g : ℕ) (m : V → V) := large d.ties d.N g m

def bill (γ f t c : ℕ) :=
  (5000 + factor f γ d.N d.q + 1154*t) * discount d.N c

def fee (γ f t c w b : ℕ) := d.bill γ f t c * d.N * b * w

end Plan

namespace Scene
variable {d : Plan ε V K} (s : Scene d M γ f t c g w P X L Y₀ z)
include s

theorem space : d.axis.len ≤ d.N := by
  rw [Axis.length_eq]
  have := s.toDesign.room
  omega

theorem pos : 0 < d.N := by have := s.toDesign.room;omega

theorem solved (l : X.m h = h) : Badge.Solved P (region All X.m h) h X.q L Y₀ := by
  have p := s.ready h trivial
  change Badge.Solved P (region All X.m (X.m h)) (X.m h) X.q L Y₀ at p
  rwa [l] at p

theorem stored (l : X.m h = h) :
    Arbor.Real P (region All X.m h) h X.q L (X.nodes h) := by
  have p := s.forest.stored h trivial
  rwa [l] at p

theorem paired (a : P.mate h ≠ h) : ∀ i, region All X.m h i → P.mate i ≠ i := by
  intro i t z
  have e : X.m i = i := s.forest.single trivial z
  rw [← t.2,e] at a
  contradiction

end Scene

end
end FastLDMI.Platter
