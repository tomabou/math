import FastLDMI.Global.Clay.Layer

/-! # Static live and auxiliary addresses for the shadow table -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Depot
open Polar Bundle Arms Arbor Finder Badge Pulse Small Isle Spoke Clay
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P : Input V K} {B L M A : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C D : Finset V} {N H R γ β : ℕ} {h i j : V} {e : U → V} {g : W → V} {k b c : U} {r w : W}
    {φ : V → K}  {u : Record U K} 
    {a : Axis U} {ω : Axis W} {v : Axis V} {s : Slots U} {X Y : Info V K} {y z : V → K}
    {t : U → K}
    {l : List V} {C' : Finset V} {f : V → ℕ} {m : V → V} 
    {J F : Matrix U U K}  {n : ℕ}


     {B' : Finset V} {l₀ : ℤ} {j' : V} {k₀ : ℕ}

structure Grid (V W : Type) where
  real : V → W
  owner : W → V
  tier : W → ℕ

def level (C : Finset V) := C.card.log2+1
def area (d : Grid V W) (C : Finset V) (w : W) : Prop :=
  d.owner w ∈ C ∧ d.tier w ≤ level C

def aux (d : Grid V W) (C : Finset V) (m : V → V) (h : V) (w : W) :=
  d.owner w ∈ C ∧ d.tier w = level C ∧ m (d.owner w) ≠ h

structure Stock (γ : ℕ) (d : Grid V W) : Prop where
  back : Function.LeftInverse d.owner d.real
  live : ∀ i, d.tier (d.real i) = 0
  zero : ∀ w, d.tier w = 0 → w = d.real (d.owner w)
  endpt : ∀ w, d.tier w ≤ level (univ : Finset V)
  volume : ∀ C : Finset V, ∀ t, 0 < t → t ≤ level (univ : Finset V) →
    (univ.filter (fun w => d.owner w ∈ C ∧ d.tier w = t)).card = C.card*(2*γ)

variable {d : Grid V W}

theorem level_mono {n m : ℕ} (t : n ≤ m) : n.log2 ≤ m.log2 := by
  by_cases y : n = 0
  · simp [y]
  exact (Nat.le_log2 (by omega : m ≠ 0)).mpr ((Nat.log2_self_le y).trans t)

theorem height (v : C ⊆ D) : level C ≤ level D :=
  Nat.succ_le_succ (level_mono (card_le_card v))

theorem subarea (v : C ⊆ D) (z : area d C w) : area d D w :=
  ⟨v z.1,z.2.trans (height v)⟩

theorem real (a : Stock γ d) : area d C (d.real i) ↔ i ∈ C := by
  simp [area,a.back i,a.live]

theorem aux_area (t : aux d C m i w) : area d C w := ⟨t.1,t.2.1.le⟩

theorem gap (u : Spoke.Top C m h) (i₀ : i ∈ sons C m) (z : i ≠ h) :
    (part C m i).card*2 ≤ C.card := by
  have f : Disjoint (part C m i) (part C m h) := by
    rw [Finset.disjoint_left]
    exact fun _ p q => z ((mem_part.mp p).2.symm.trans (mem_part.mp q).2)
  have g := card_le_card (Finset.union_subset (smaller C m i) (smaller C m h))
  rw [card_union_of_disjoint f] at g
  have := u.2 i i₀
  omega

theorem above (c : 0 < C.card) (h : C.card*2 ≤ D.card) : level C < level D := by
  have w := level_mono h
  rw [Nat.mul_comm,Nat.log2_two_mul c.ne'] at w
  exact Nat.succ_lt_succ w

theorem separate (v : Spoke.Top C m h) (i₀ : i ∈ sons C m)
    (z : aux d C m h w) : ¬ area d (part C m i) w := by
  intro p
  have g := above (card_pos.mpr ⟨_,p.1⟩) (gap v i₀
    (fun n => z.2.2 ((mem_part.mp p.1).2.trans n)))
  exact (g.not_ge (z.2.1 ▸ p.2))

end
end FastLDMI.Global.Depot
