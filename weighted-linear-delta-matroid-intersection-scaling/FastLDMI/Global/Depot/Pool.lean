import FastLDMI.Global.Depot.Build
import FastLDMI.Pulse.Sum

/-! # A metered list of exactly the side addresses -/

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
    {d : Grid V W} {t₀ : ℕ} {pool : List W} {r₀ : W → V}


def want (v : Axis V) (d : Grid V W) (C : Finset V) (m : V → V) (h : V)
    (k : ℕ) (i : W) := do
  let a ← ref d.owner
  let b ← ref d.tier
  let x ← Pulse.read a i
  let y ← Pulse.read b i
  let r ← bit C x
  let t ← Pulse.le y k
  let z ← Pulse.le k y
  let g ← Pulse.read m x
  let w ← equal v g h
  let n ← Pulse.neg w
  let e ← Pulse.both t z
  let f ← Pulse.both e n
  Pulse.both f r

theorem want_val (v : Axis V) :
    (want v d C m h (level C) w).val ↔ aux d C m h w := by
  simp only [want,bind_val,ref_val,Pulse.both_val,Pulse.neg_val,equal,Pulse.read,Pulse.le,
    bit,decide_eq_true_eq,aux]
  exact ⟨fun u => ⟨u.2,le_antisymm u.1.1.1 u.1.1.2,u.1.2⟩,fun u =>
    ⟨⟨⟨u.2.1.le,u.2.1.ge⟩,u.2.2⟩,u.1⟩⟩

theorem want_time (v : Axis V) (d : Grid V W) (C : Finset V) (m : V → V) (h : V)
    (k : ℕ) (i : W) : (want v d C m h k i).time ≤ 50 := by
  simp only [want,bind_time,ref_time,Pulse.both,Pulse.neg,equal,Pulse.read,Pulse.le,
    bit,test_time,ite_self];decide

def extract (v : Axis V) (ω : Axis W) (d : Grid V W) (C : Finset V) (m : V → V)
    (h : V) (level : ℕ) := do
  let g ← Pulse.mask ω (want v d C m h level)
  Pulse.collect ω g

def Reserved (d : Grid V W) (C : Finset V) (m : V → V) (h : V) (pool : List W) :=
  pool.Nodup ∧ ∀ w, w ∈ pool ↔ aux d C m h w

theorem extract_ok (v : Axis V) (ω : Axis W) :
    (extract v ω d C m h (level C)).Ensures (Reserved d C m h) (8+ω.len*81) := by
  constructor
  · simp only [extract,bind_val,collect_val]
    refine ⟨ω.nodup.filter _,fun w => ?_⟩
    simp [ω.contains,mask_val,want_val]
  unfold extract
  have a := mask_le ω (want_time v d C m h (level C))
  rw [bind_time]
  apply le_trans (Nat.add_le_add (Nat.add_le_add_right a 1) (collect_le ..))
  ring_nf;omega

variable (a₀ : Stock γ d) (z₀ : Reserved d C m h pool)
include a₀ z₀

theorem Reserved.size :
    pool.length = (C.card - (part C m h).card)*(2*γ) := by
  let D := C \ part C m h
  have y : pool.toFinset =
      univ.filter (fun w => d.owner w ∈ D ∧ d.tier w = level C) := by
    ext w
    simp [z₀.2,D,aux]
    grind
  rw [← List.toFinset_card_of_nodup z₀.1,y,a₀.volume _ (level C) (Nat.succ_pos _) (height (subset_univ _)),
    card_sdiff_of_subset (smaller ..)]

theorem Reserved.enough (u : (part C m h).card < C.card) :
    Pool d.real pool (γ*((C.card-(part C m h).card)+1)) := by
  constructor
  · exact z₀.1
  · rw [z₀.size a₀]
    have b : 1 ≤ C.card-(part C m h).card := by omega
    nlinarith only [Nat.mul_le_mul_left γ b]
  intro w z j t
  have g := ((z₀.2 w).mp z).2.1
  rw [t,a₀.live,level] at g;omega

end
end FastLDMI.Global.Depot
