import FastLDMI.Tier.Install.Bill

/-! # Updating the physical ledger and its saved total -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Install
open Polar Arbor Sectional Numeric Scaling Traverse Pulse Rewrite
noncomputable section
variable {T I K : Type} [DecidableEq T] [DecidableEq I] [Fintype T] [Fintype I] [Field K]
  {A : Mat (Axes T I) K} {c : Record I} {U t : Finset T} {p : T → ℤ} {w : I → ℤ}
  {P Q : Book (Axes T I) K} {u u₀ : Store (Axes T I) K} {Y Z : Bin (Axes T I) K}
  {M N : Polar.Change (Axes T I) K} {C d : Finset I}
  {D : Finset (Axes T I)} {x : Traverse.State (Axes T I) K}
  {S : Selection (Axes T I) K} {o : Axes T I → ℤ}

variable {m k : ℕ} {e : Axes T I ≃ Fin m} {r : Axis (Axes T I)}
  {F : Stream.Jobs (Axes T I) K k} {J : Finset (Fin m)}
  {X : Stream.Square K m k} {R : Matrix (Fin k) (Fin m) K} {v : Reform.Archive K k m}
  {policy : Policy} {z : Route.Locus policy F} {θ : Axes T I → Axes T I}


def findHits (b : Axis I) (D : Finset (Axes T I)) :=
  mask b fun i => do
    let j ← ref (Sum.inl (β:=I) i)
    let k ← ref (Sum.inr (α:=T) j)
    bit D k

def stamp (a : Axis T) (b : Axis I) (c : Record I) (C : Finset I)
    (t : Finset T) (p : T → ℤ) (w : I → ℤ) (D : Finset (Axes T I)) := do
  let d ← findHits b D
  let s ← ref c.saved
  let y ← delta b s d
  let q ← tick b w s
  let x ← fee a t p
  let z ← fee b d q
  let h ← ref c.offset
  let L ← intAdd x x
  let G ← intAdd z z
  let k ← intAdd h L
  let m ← intSub k G
  ref (Record.mk y C m)

omit [Fintype T] [Fintype I] in
theorem findHits_val (b : Axis I) (D : Finset (Axes T I)) :
    (findHits b D).val = hits D := by
  ext i; simp [hits,findHits,mask_val,Axis.mem_bits,bit]

omit [Fintype T] [Fintype I] in
theorem findHits_time (b : Axis I) (D : Finset (Axes T I)) :
    (findHits b D).time ≤ 4+b.len*11 :=
  mask_le b (n:=7) (fun _ => le_rfl)

theorem stamp_val (a : Axis T) (b : Axis I) (c : Record I) (C : Finset I)
    (t : Finset T) (p : T → ℤ) (w : I → ℤ) (D : Finset (Axes T I)) :
    (stamp a b c C t p w D).val = stamped c C (hits D) t p w := by
  simp only [stamp,bind_val,ref_val,findHits_val,delta_val,tick_val,fee_val,intAdd,intSub,
    stamped,two_mul]
  rfl

theorem stamp_time (a : Axis T) (b : Axis I) (r : Axis (Axes T I)) (c : Record I)
    (C : Finset I) (t : Finset T) (p : T → ℤ) (w : I → ℤ) (D : Finset (Axes T I)) :
    (stamp a b c C t p w D).time ≤ 96*(r.len+1) := by
  have y : r.len = a.len + (b.len+b.len) := by
    simp [Axis.length_eq,Axes]
  have f := findHits_time b D
  have g := delta_time b c.saved (hits D)
  have h := tick_time b w c.saved
  have j := fee_time a t p
  have l := fee_time b (hits D) (flipPrice w c.saved)
  simp only [stamp,bind_val,bind_time,ref_val,ref_time,findHits_val,tick_val,intAdd,intSub]
  omega


end
end FastLDMI.Tier.Install
