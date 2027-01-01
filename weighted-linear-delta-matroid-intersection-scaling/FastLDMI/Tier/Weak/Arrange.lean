import FastLDMI.Tier.Weak.Seats

/-! # Metered matching of all real axes to distinct singleton positions -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Weak
open Polar Bundle Arbor Motion Port Sectional Gliding.Weak
noncomputable section
variable {V U W K : Type} [DecidableEq V] [Fintype V] [Field K]
    [DecidableEq W] [Fintype W] [DecidableEq U] [Fintype U]
    {P Q : Book V K} {Y Z : Bin V K} {L M N : Polar.Change V K}
    {X A B : Matrix V V K} {x y : Store V K} {c d : V → Prop} {h i j : V}
    {q p : V → ℤ} {e : U → V} {C D J : Finset V}
    {m n a b : ℕ}


variable {δ : ℤ} {t r : Finset V} {g : V → V} {alg : Algorithm V K} {κ : ℕ}

variable {z : Store V K} {R : Matrix V V K} {f u : Action V K}

variable {σ τ : V → V}


open Pulse

def singles (σ : V → V) := univ.filter fun i => σ i = i
def reals (σ : V → V) := univ.filter fun i => σ i ≠ i

@[simp] theorem in_singles : i ∈ singles σ ↔ σ i = i := by simp [singles]
@[simp] theorem in_reals : i ∈ reals σ ↔ σ i ≠ i := by simp [reals]

structure Shuttle (σ τ : V → V) : Prop where
  inverse : Function.Involutive τ
  fixed : ∀ i, σ i ≠ i → σ (τ i) = τ i

def screen (v : Axis V) (σ : V → V) (b : Bool) :=
  mask v fun i => do
    let j ← Pulse.read σ i
    let h ← equal v j i
    Pulse.xor b h

theorem screen_pos (v : Axis V) (σ : V → V) :
    (screen v σ true).val = reals σ := by
  ext i; simp [screen,mask_val,Axis.mem_bits,Pulse.read,equal,Pulse.xor]

theorem screen_neg (v : Axis V) (σ : V → V) :
    (screen v σ false).val = singles σ := by
  ext i; simp [screen,mask_val,Axis.mem_bits,Pulse.read,equal,Pulse.xor]

theorem screen_time (v : Axis V) (σ : V → V) (b : Bool) :
    (screen v σ b).time ≤ 4+v.len*15 :=
  mask_le v (n:=11) (fun _ => le_rfl)

def arrange (v : Axis V) (σ : V → V) := do
  let x ← screen v σ true
  let y ← screen v σ false
  let l ← collect v x
  let r ← collect v y
  deal v l r

theorem arrange_value (v : Axis V) (s : Tiny.seats σ) :
    Shuttle σ (arrange v σ).val := by
  simp only [arrange,bind_val,screen_pos,screen_neg]
  obtain ⟨a,b,c⟩ := Tiny.collect_card v (reals σ)
  obtain ⟨d,e,f⟩ := Tiny.collect_card v (singles σ)
  have r := deal_fits v a d (fun i p z =>
    (in_reals.mp ((b i).mp p)) (in_singles.mp ((e i).mp z))) (by rw [c,f];exact s)
  exact ⟨r.inverse,fun i h => in_singles.mp ((e _).mp (r.moved _ ((b _).mpr (in_reals.mpr h))))⟩

theorem arrange_time (v : Axis V) (σ : V → V) :
    (arrange v σ).time ≤ 26+v.len*111 := by
  have a := screen_time v σ true
  have d := screen_time v σ false
  have b := collect_le v (reals σ)
  have c := collect_le v (singles σ)
  have t := deal_time v (collect v (reals σ)).val (collect v (singles σ)).val
  rw [(Tiny.collect_card v (reals σ)).2.2] at t
  have h := card_le_univ (reals σ)
  rw [← v.length_eq] at h
  simp only [arrange,bind_time,bind_val,screen_pos,screen_neg]
  omega

end
end FastLDMI.Tier.Weak
