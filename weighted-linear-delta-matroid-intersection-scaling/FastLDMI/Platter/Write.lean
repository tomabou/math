import FastLDMI.Platter.Mask

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Platter
open Global Global.Finder Polar Bundle Arms Arbor Scaling Small
noncomputable section
set_option synthInstance.maxSize 1800
variable {V U K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U]
    {P : Input V K} {L A B : Matrix V V K} {x : Bed V K} {X : Store V K}
    {m : V → V} {h i j : V} {e : U → V} {k : U}
    {Y : Badge.Info V K} {Z : V → Badge.Info V K} {H D : Finset V}
    {z : V → Spoke.Cell V K} {u : Record U K} {v : Axis V} {a : Axis U}
    {N M R γ b c t n f : ℕ} {ε : ℝ}

open Pulse Spoke

def addition (a : Axis U) (e : U → V) (d : Finset U) (x : V → Bool) := do
  let u ← tab a fun i => do
    let b ← bit d i
    test b (fun _ => ref true) fun _ => do
      let j ← Pulse.read e i
      Pulse.read x j
  scatter a e x u

theorem addition_ok (a : Axis U) (r : Function.Injective e) (d : Finset U) (x : V → Bool) :
    (addition a e d x).Ensures (Union x (· ∈ d.image e)) (8+a.len*39) := by
  let p := fun i => do
    let b ← bit d i
    test b (fun _ => ref true) fun _ => do
      let j ← Pulse.read e i
      Pulse.read x j
  have b := tab_le a (p:=p) (n:=13) (by
    intro i
    simp only [p,bind_time,bit,test_time,ref_time,Pulse.read];split <;> decide)
  have t := scatter_ok a r x (tab a p).val
  constructor
  · intro j
    change (scatter a e x (tab a p).val).val j ↔ _
    by_cases g : ∃ i, e i = j
    · obtain ⟨i,rfl⟩ := g
      have w : e i ∈ d.image e ↔ i ∈ d := by simp [mem_image,r.eq_iff]
      simp only [t.1.1, w]
      by_cases h : i ∈ d <;> simp [p,bit,tab_val,test_val,Pulse.read,h]
    have z : j ∉ d.image e := fun y => by
      obtain ⟨i,_,q⟩ := mem_image.mp y
      exact g ⟨i,q⟩
    rw [t.1.2 _ (not_exists.mp g),or_iff_left z]
  change (tab a p).time + 1 + (scatter a e x (tab a p).val).time ≤ _
  have := t.2
  omega

def touch (a : Axis U) (e : U → V) (idx : V → U)
    (w : U → Finset U) : Writer V := fun i x => do
  let j ← Pulse.read idx i
  let d ← Pulse.read w j
  addition a e d x

theorem touch_ok (a : Axis U) {idx : V → U} (r : Function.LeftInverse idx e)
    (t : Span (region All m h) e) (d : Badge.Contained (region All m h) Y) (γ : ℕ) :
    Marks (part univ m h) h Y.output (amount γ (part univ m h))
      (touch a e idx (Y.read e).pick) := by
  intro i g _ x
  have l : Span (Isle.inside (part univ m h)) e := by rwa [members]
  have p : 0 < (part univ m h).card := card_pos.mpr ⟨_,g⟩
  obtain ⟨i,rfl⟩ := l.fill _ g
  have v := addition_ok a t.inj ((Y.read e).pick i) x
  rw [image t d] at v
  simp only [touch,Ensures,bind_time,bind_val,Pulse.read,r i]
  refine ⟨v.1,?_⟩
  have u := v.2
  rw [Spoke.length a l] at u
  have b : (part univ m h).card ≤ (γ+1)*(part univ m h).card^2 :=
    (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  unfold Spoke.amount
  rw [mul_assoc]
  omega

end
end FastLDMI.Platter
