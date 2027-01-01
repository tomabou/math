import FastLDMI.Global.Cache.Contract
import FastLDMI.Pulse.Steps

/-! # Enumerating both orientations of the dyadic bands -/

open Matrix Finset LDMI LDMI.Check Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Cache
open Polar Arbor Numeric Scaling
noncomputable section
set_option synthInstance.maxSize 1800

variable {T I K : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
    [Field K] [DecidableEq K] {V W : Type} [Fintype V] [DecidableEq V]
    {n m i N M R H u a β τ k c b γ δ j : ℕ}
    {F Q : Chart T I K} {X Y : Store (Axes T I) K}
    {L J : Square T I K} {G : Cargo T I K}
    {t : Finset T} {d : Finset I} {α : I → ℤ} {y : Numeric.Face T I K}
    {A : Mat (Axes T I) K} {data : Data T I}



namespace SizePlan
open Delivery
variable {ε : ℝ} {q : Arithmetic ε} {w : Axis V} {d₀ : Label m i}


open Pulse

def bands (b : ℕ) : Finset ℕ := (Finset.range b).image (fun i => 2^i)

theorem belongs : k ∈ bands b ↔ ∃ i < b, 2^i = k := by simp [bands]

theorem smaller (h : k ∈ bands b) : k < 2^b := by
  obtain ⟨i,e,rfl⟩ := belongs.mp h
  exact Nat.pow_lt_pow_right (by decide) e

theorem present (h : k ∈ bands b) : 0 < k := by
  obtain ⟨_,_,rfl⟩ := belongs.mp h
  exact Nat.pow_pos (by decide)

theorem bands_next (b : ℕ) : bands (b+1) = insert (2^b) (bands b) := by
  rw [bands,bands,range_add_one,image_insert]

theorem bands_len (b : ℕ) : (bands b).card ≤ b :=
  card_image_le.trans (card_range b).le

theorem covers (h : Fintype.card V ≤ N) : Press.CoversAll (bands (bits N)) V := by
  refine ⟨belongs.mpr ⟨0,bits_pos _,rfl⟩,?_⟩
  rintro _ a ⟨j,rfl⟩
  refine belongs.mpr ⟨j,?_,rfl⟩
  exact lt_of_not_ge fun e =>
    (a.trans h).not_gt ((bits_cover N).trans_le (Nat.pow_le_pow_right (by decide) e))

def shift (i : Fin b) (s : ℕ × List Delivery.Tag) := do
  let k ← Pulse.fst s
  let l ← Pulse.snd s
  let a ← Pulse.join k false
  let z ← Pulse.join k true
  let p ← Pulse.cons a l
  let q ← Pulse.cons z p
  let r ← Pulse.plus k k
  Pulse.join r q

def tags (b : ℕ) := do
  let s ← Pulse.join 1 ([] : List Delivery.Tag)
  let t ← Pulse.steps s (@shift b) b le_rfl
  Pulse.snd t

theorem menu (b : ℕ) : Delivery.Menu (bands b) (tags b).val := by
  suffices ∀ n (h : n ≤ b), let s := (steps (1,[]) (@shift b) n h).val
      s.1 = 2^n ∧ Delivery.Menu (bands n) s.2 from (this b le_rfl).2
  intro n h
  induction n with
  | zero => exact ⟨rfl,.nil,by simp [bands,steps]⟩
  | succ n ih =>
    let v := (steps (1,[]) (@shift b) n (Nat.le_of_succ_le h)).val
    obtain ⟨e,o,r⟩ := ih (Nat.le_of_succ_le h)
    change v.1 = 2^n at e
    change v.2.Nodup at o
    change ∀ x, x ∈ v.2 ↔ x.1 ∈ bands n at r
    change v.1+v.1 = 2^(n+1) ∧ Menu (bands (n+1)) ((v.1,true)::(v.1,false)::v.2)
    rw [e,bands_next]
    have t : 2^n ∉ bands n := fun a => (smaller a).false
    refine ⟨by rw [pow_succ,Nat.mul_two],?_,?_⟩
    · simp [r,t,o]
    rintro ⟨k,b⟩
    cases b <;> simp [r]

theorem tags_time (b : ℕ) : (tags b).time ≤ 11+b*50 := by
  have t := steps_le (p:=@shift b) (1,[]) (n:=36) (fun _ _ => le_rfl) (le_refl b)
  simp only [tags,bind_time,Pulse.join,Pulse.snd]
  omega

end SizePlan

end
end FastLDMI.Global.Cache
