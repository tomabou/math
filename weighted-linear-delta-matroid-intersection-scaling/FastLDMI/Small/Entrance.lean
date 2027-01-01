import FastLDMI.Small.Layer

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Small
open Arbor Polar Motion Isle Stability Rise
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {d : Decision V K} {b : Bed V K} {a : V → Twig V K} {u : ℤ} {m : V → V}
variable {W : Type} [Fintype W] [DecidableEq W] {B A n r fee : ℕ} {D : Finset V}

def trial (C : Finset V) (m : V → V) (S : V → Answer V K) (f : V → K) :=
  f ᵥ* cut C (rotate m S)

theorem trial_zero (C : Finset V) (m : V → V) (S : V → Answer V K) (f : V → K)
    (i : V) (p : i ∉ C) : trial C m S f i = 0 := by
  simp [trial,vecMul,dotProduct,Isle.cut,p]

theorem trial_view (s : Span (inside C) e) (m : V → V) (S : V → Answer V K) (f : V → K) :
    trial C m S f ∘ e = (f ∘ e) ᵥ* (rotate m S).submatrix e e := by
  rw [← cut_sub s (rotate m S)]
  funext j
  symm
  apply s.sum (fun i => f i * cut C (rotate m S) i (e j))
  intro i p; simp [Isle.cut,show i ∉ C from p]

def start (C : Finset V) (x : Store V K) (S : V → Answer V K) := expand C (joined C x S)
def initial (C : Finset V) (m : V → V) (S : V → Answer V K) (h : V) (f : V → K) :=
  (cut C (rotate m S)).updateRow h (trial C m S f)
variable {S : V → Answer V K} {Z : V → Matrix V V K}

namespace Children
variable (w : Children r P Q C x L S Z)
include w

theorem entrance (s : Span (inside C) e) (n : ∀ i ∈ C, P.mate i ≠ i) (h : V) (f : V → K) :
    Leap.Origin e C P Q x h f L (start C x S) (diagonal C (blockMap x.m Z)) (trial C x.m S f) := by
  have g : Alt Q.mat := by rw [w.raise.mat]; exact w.raise.alt
  refine ⟨⟨Extend.forest w.forest g,fun i p => by rw [w.raise.same]; exact n i p,g⟩,
    s,w.raise,w.old,?_,?_,trial_zero _ _ _ _,?_⟩
  · have a := w.price s
    constructor
    · rw [bridge,Isle.diag_sub s]; exact a.down
    rw [bridge,Isle.diag_sub s]; exact a.up
  · rw [trial_view s,w.bridge_eq s,Source,bridge,bridge,Isle.diag_sub s]
  intro i p j d t
  change pad C (unionM x.m S) i = pad C (unionM x.m S) j at t
  simp only [pad,p,d,if_true] at t
  exact w.refines p d t

theorem clip_start : Tier.Normal r .empty (inside C) (start C x S) := by
  intro i p
  have v : region (inside C) (pad C (joined C x S).m) (pad C (joined C x S).m i) =
      region (inside C) (joined C x S).m ((joined C x S).m i) := by
    ext j
    by_cases a : j ∈ C <;> simp [region,Isle.inside,pad,show i ∈ C from p,a]
  simp only [start,expand,v]
  rw [show pad C (joined C x S).m i = _ from if_pos (show i ∈ C from p),
    if_pos (show (joined C x S).m i ∈ C from w.forest.internal p)]
  exact w.normal i p

theorem initial_sub (s : Span (inside C) e)
    (z : Branch P (inside C) h q M l f x.toBed L) :
    (initial C x.m S h f).submatrix e e = bridge (diagonal C (blockMap x.m Z)) M e := by
  obtain ⟨k,d⟩ := s.fill _ z.center
  rw [bridge,z.map s k d,Isle.diag_sub s,Matrix.mul_assoc]
  change _ = fan k (f ∘ e) * bridge (blockMap x.m Z) L e
  rw [← w.bridge_eq s,Polar.fan,updateRow_mul,Matrix.one_mul,← trial_view s]
  ext i j
  simp only [initial,submatrix_apply,Matrix.updateRow_apply,Function.comp_apply,Isle.cut,of_apply,
    if_pos (show e i ∈ C ∧ e j ∈ C from ⟨s.mem i,s.mem j⟩),← d,s.inj.eq_iff]

end Children


end
end FastLDMI.Small
