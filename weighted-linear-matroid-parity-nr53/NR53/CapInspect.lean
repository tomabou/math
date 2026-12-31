import NR53.CapRead
import NR53.Preset
import NR53.FlagScan

/-! Read the prices of all pairs of consumed units up to the prescribed horizon. Trial k is a single coordinate at the corresponding gate. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ordinary
open Finset Matrix Module Skew
variable {F : Type} [Field F] {r p : ℕ} {A : Mat F r p}
  {J K : Selection p} {S T : Selection r} {e : LocalAxes J S ≃ Fin r}
open Wedge Skew.Hubs
variable {e₀ : ℕ} {L : Prices r e₀} {w : Fin p → ℤ} {Q : Finset (Name p S)}
open Front
variable {n : ℕ} {D : Family F (Fin n) (Name p S)} {H : Type}
  {R : Hubs D H} {x : PricedData F} {g : Fin n → Prop}
  {place : End p S → Fin n}
variable {M : ℕ} {d : Mem ℕ}
variable [DecidableEq F] [Fintype H] {live : Mem Bool} {i : ↥S}
  {I : Type*} {Y : I → ℝ}

section

def queryGates (x : PricedData F) (d : Mem ℕ) (r M : ℕ) : Packet F :=
  let t := 4*M+2
  ((x,0,t,fun _ => t),r,rectangle r x.1.1.1
    (fun i j => if x.1.2.1 (d i) = j then 1 else 0))

def readGates (x : PricedData F) (d : Mem ℕ) (r M : ℕ) :=
  readAll (queryGates x d r M) (4*M)

def tariffAt (R : Hubs D H) (x : PricedData F) (i : ↥S) (v : ℤ) :=
  ∃ Q, R.success (axis F (R.hub (R.tag (.inr i)))) Q ∧
    ∑ j ∈ Q, pairPrice R (evalAt n x.2) j = v

namespace SignedChart
variable (a : SignedChart A e w (shift L M) R place g x)
  (f : ∀ i : ↥S, d i.val.val = (R.tip (.inr i)).val)
include a

omit [DecidableEq F] [Fintype H] in
theorem tariff_eq (h₀ : Completed A J S) (v : ℤ) :
    tariffAt R x i v ↔ ∃ K T, Augment A J S K T ∧ i.val ∈ S \ T ∧
      v = 2*slack w L J S K T + 4*M := by
  have t := a.toPhysical.temporary i
  have j := a.toPhysical.dummy_gate i
  simp only [tariffAt,t.selected a.isolated j,a.price]
  constructor
  · rintro ⟨Q,⟨l,b⟩,rfl⟩
    obtain ⟨K,T,z⟩ := describe J Q
    have h := (a.toPhysical.detects h₀ z).mp b
    exact ⟨K,T,h,(z.unit i).mp l,by rw [z.total_charge,shift_slack h];ring⟩
  · rintro ⟨K,T,h,c,rfl⟩
    obtain ⟨Q,z⟩ := encode J K h.2.1
    refine ⟨Q,⟨(z.unit i).mpr c,(a.toPhysical.detects h₀ z).mpr h⟩,?_⟩
    rw [z.total_charge,shift_slack h];ring

include f in
theorem capped (i : ↥S) :
    CutResult (tariffAt R x i) (4*M) (readGates x d r M i.val.val) := by
  let z := queryGates x d r M
  let j := R.hub (R.tag (.inr i))
  have a₀ := a.on_root d
  have u : OnRoot R z.1 := ⟨a₀.data,a₀.pair,a₀.base,a₀.same⟩
  have t : trialRow n z i.val.val = axis F j := by
    ext k
    simp only [z,trialRow,plainRow,queryGates]
    rw [rectangle_in _ i.val.isLt (show k.val < x.1.1.1 by rw [a.layout.length];exact k.isLt)]
    rw [f,a.layout.hub]
    change (if j.val = k.val then (1:F) else 0) = _
    by_cases l : j = k
    · subst k; simp [axis]
    · rw [ite_eq_right (fun e => l (Fin.ext e)),axis,Pi.single_eq_of_ne (Ne.symm l)]
  have p : evalAt n z.1.1.2 j = z.1.2.1 := a.zero _ (by
    rw [a.isolated.onGate _ (a.toPhysical.dummy_gate i)]
    exact one_ne_zero)
  have m := read_zero_bid (x:=z) (L:=4*M) u (fun _ => le_rfl)
    (seed_sound a.toPhysical.clean) i.val.isLt
    (by rw [t];exact axis_quote p) le_rfl
  rw [t] at m
  have b : fees R (seedParts R z.1) (axis F j) = tariffAt R x i :=
    funext fun w => propext (leaf_fees _ _ _ _ w)
  rwa [b] at m

end SignedChart

end

/-! A failed simultaneous inequality is witnessed by one terminal gate below threshold. Comparing the scalar quote only when the row is present also handles M = 0. -/
section

def alarm (r M : ℕ) (live : Mem Bool) (c : Mem (Bool × ℤ)) :=
  NR53.flagged r (fun i => live i && (c i).1 && decide ((c i).2 < (↑(4*M:ℕ):ℤ)))

def exceeds (x : PricedData F) (d : Mem ℕ) (r M : ℕ) (live : Mem Bool) :=
  alarm r M live (readGates x d r M)

namespace SignedChart
variable (a : SignedChart A e w (shift L M) R place g x)
  (f : ∀ i : ↥S, d i.val.val = (R.tip (.inr i)).val)
  (u : Completed A J S)
include a f u

theorem below {i : ↥S} :
    let b := readGates x d r M i.val.val
    b.1 = true ∧ b.2 < (↑(4*M:ℕ):ℤ) ↔
    ∃ K T, Augment A J S K T ∧ i.val ∈ S \ T ∧ slack w L J S K T < 0 := by
  let b := readGates x d r M i.val.val
  have t : CutResult (tariffAt R x i) (4*M) b := a.capped f i
  constructor
  · rintro ⟨h,l⟩
    obtain ⟨K,T,p,q,m⟩ := (a.tariff_eq u b.2).mp (t.2 h).1.1
    refine ⟨K,T,p,q,?_⟩
    change b.2 < (↑(4*M:ℕ):ℤ) at l
    omega
  · rintro ⟨K,T,p,q,m⟩
    let v := 2*slack w L J S K T + 4*(M:ℤ)
    have y : tariffAt R x i v := (a.tariff_eq u v).mpr ⟨K,T,p,q,rfl⟩
    have j : v < (↑(4*M:ℕ):ℤ) := by unfold v; omega
    have h := t.1.mpr ⟨v,y,j.le⟩
    exact ⟨h,lt_of_le_of_lt ((t.2 h).1.2 v y) j⟩

theorem exceeds_iff (m : ∀ i : Fin r, live i.val = true ↔ i ∈ S) :
    exceeds x d r M live = true ↔ ∃ K T, Augment A J S K T ∧ slack w L J S K T < 0 := by
  simp only [exceeds,alarm,NR53.flagged_iff,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨j,b,⟨s,h⟩,l⟩
    let i : ↥S := ⟨⟨j,b⟩,(m _).mp s⟩
    obtain ⟨K,T,q,_,t⟩ := (a.below (i:=i) f u).mp ⟨h,l⟩
    exact ⟨K,T,q,t⟩
  · rintro ⟨K,T,p,l⟩
    obtain ⟨j,h⟩ := card_pos.mp (show 0 < (S \ T).card by rw [p.2.2];decide)
    let i : ↥S := ⟨j,(mem_sdiff.mp h).1⟩
    obtain ⟨y,b⟩ := (a.below (i:=i) f u).mpr ⟨K,T,p,h,l⟩
    exact ⟨j.val,j.isLt,⟨(m j).mpr i.property,y⟩,b⟩

end SignedChart

end

end NR53.Ordinary
