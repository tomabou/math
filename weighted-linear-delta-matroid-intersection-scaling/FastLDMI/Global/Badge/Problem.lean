import FastLDMI.Global.Badge.Read

/-! # The heavy solver input from the live disjoint components -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Badge
open Polar Bundle Arms Arbor Finder
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P : Input V K} {B L M A : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C : V → Prop} {h i j : V} {e : U → V} {g : W → V} {k b c : U} {r : W}
    {φ : V → K} {l : ℤ} {u : Record U K} {w : Record W K}
    {X Y : Info V K} {heads : Heads (NamesAt x e)}

def EvenLegal (P : Input V K) := ∀ D, P.paired id D → D.card % 2 = 0

theorem plant_even {T I : Type} (F : Chart T I K) : EvenLegal (plant F) := by
  intro D u
  obtain ⟨d,rfl⟩ := (paired F D).mp u
  simp [axes]
  omega

def Info.contact (X : Info V K) (x : Bed V K) (e : U → V) :=
  gram (X.grade.submatrix e e) (cutB e x)

def Info.probe (X : Info V K) (x : Bed V K) (e : U → V) (k : U) (φ : V → K) :=
  X.grade.submatrix e e *ᵥ cutF e x k φ

namespace Ready
variable (d : Ready P C x L X) (a : Branch P C h q M l φ x L)
    (s : Span C e) (z : ∀ i, e (heads i).val = i.val)
include d a s z

theorem child_even (o : EvenLegal P) (b : U) :
    (univ.filter fun i => (d.family a.low s z).slots.hub i = b).card % 2 = 0 := by
  let y := d.family a.low s z
  let D := univ.filter fun i => y.slots.hub i = b
  have p : P.paired e D := by
    intro i t
    obtain ⟨j,m⟩ := s.fill _ (a.low.mate (s.mem i))
    refine ⟨j,mem_filter.mpr ⟨mem_univ _,?_⟩,m,?_⟩
    · exact Eq.trans (s.inj (by rw [d.hub a.low s z,d.hub a.low s z,m,a.low.same (s.mem i)]))
        (mem_filter.mp t).2
    exact fun r => a.ordinary _ (s.mem i) (m.symm.trans (congrArg e r.symm))
  have v := o _ (embedded_pair D p s.inj)
  rw [card_image_of_injective D s.inj] at v
  exact v

theorem problem (m : e k = h) (t : Alt P.mat) (v : Honest P) (o : EvenLegal P)
    (y : x.m (e b) = e b) :
    Heavy.Problem (d.family a.low s z).slots (X.contact x e) (X.probe x e k φ)
      b (X.price ∘ e) (x.q h) := by
  have p := complete_source a s m z (shelf := d.family a.low s z) t v (d.sound a.low s z)
  rw [d.rows a.low s z] at p
  refine ⟨p,d.ordered a.low s z,s.inj ((d.hub a.low s z _).trans y),d.child_even a s z o _,?_,?_⟩
  · intro i j n
    rw [Info.contact,d.contact a.low s,tight_apply] at n
    by_contra w
    exact n (if_neg w)
  intro i n
  rw [Info.probe,d.functional a.low s a m] at n
  by_contra w
  exact n (if_neg w)

end Ready

end
end FastLDMI.Global.Badge
