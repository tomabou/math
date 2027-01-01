import FastLDMI.Arms.Route.Walk
import FastLDMI.Arms.TF.Solve

/-! # One fixed terminal pair

The source survey and the ordered sites are reused. Only visited sites
require compilation of their terminal circuit. The summed preparation
cost is quadratic up to the logarithmic factors of the splitter.
-/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.Route
open Polar TF

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h : V → V} {B : Matrix V V K} {s t u q : Finset V}
    {X Y : Site V K} {P Q L : List (Site V K)} {f r g x y : V → K}

open Dag Scalar
variable [DecidableEq K]
    {D : Splitter V K} {Z : List V} {b k m n : ℕ}

inductive Ask (B : Matrix V V K) (D : Splitter V K) : Action V K
  | ask {X E b r q t} : Build standardOrder B D X E b → Choose E r q t →
    Ask B D X r q (b+t+steps [.read,.jump,.read,.jump,.write])

def budget (b k : ℕ) := prep b k + 2*TF.rate k + 100

theorem ask_available (axis : Axis V) (p : Clean h B X.zone) (a : X.Active h B)
    (y : X.zone.card ≤ 2^k) (v : Splits h B D b) :
    Available h B (Ask B D) (budget b k) X := by
  have e := solve (ol := standardOrder) axis p a y v
  constructor
  · intro r n
    obtain ⟨E,b,w⟩ := e.1
    obtain ⟨_,_,_,q,g⟩ := e.2 _ _ w
    obtain ⟨x,t,m⟩ := choose_exists q g n
    exact ⟨x,_,.ask w m⟩
  intro r n q t z
  cases z with
  | ask w m =>
    obtain ⟨u,_,_,p',g⟩ := e.2 _ _ w
    obtain ⟨h,j,l⟩ := m.sound p' g n
    refine ⟨h,j,?_⟩
    have g' : 1 ≤ X.zone.card^2 := Nat.one_le_pow _ _
      (card_pos.mpr (show X.zone.Nonempty from ⟨_,a.mem⟩))
    simp only [steps,List.length_cons,List.length_nil,budget]
    ring_nf at *
    omega

inductive Run (B : Matrix V V K) (D : Splitter V K) (P : List (Site V K))
    (f r : V → K) : List V → ℕ → Prop
  | execute {q m} :
      Walk B (Ask B D) (marks B f P).result r q m →
      Run B D P f r q ((marks B f P).time+m+steps [.read,.jump,.read,.jump,.write])

theorem Flow.program (axis : Axis V) (z : Flow h B f s P t)
    (y : s.card ≤ 2^k) (v : Splits h B D b) (r : V → K) :
    (∃ Z n, Run B D P f r Z n) ∧
    (∀ Z n, Run B D P f r Z n → Z.Nodup ∧ Answer h B s f r Z.toFinset ∧
      n ≤ (budget b k+150)*s.card^2+11) := by
  have u (X) (h : X ∈ P) := ask_available axis (z.march.clean_site z.clean h)
    (z.march.member h).1 ((card_le_card (z.march.member h).2.1).trans y) v
  obtain ⟨Z,n,e⟩ := walk_exists u f r
  refine ⟨⟨_,_,.execute e⟩,fun Z n q => ?_⟩
  cases q with
  | execute j =>
    obtain ⟨m,u,t⟩ := j.correct u z
    refine ⟨m,u,?_⟩
    have h := z.mark_bound
    simp only [steps,List.length_cons,List.length_nil]
    ring_nf at *
    omega

end FastLDMI.Arms.Route
