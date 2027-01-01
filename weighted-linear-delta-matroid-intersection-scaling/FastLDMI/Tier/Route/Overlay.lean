import FastLDMI.Tier.Route.Leaves

/-! # Augmenting the pending grid with the internal contacts of the exposed pairs -/


open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Route
open Polar Arbor Traverse Stream MM MM.Schur Polar.Frontier
noncomputable section
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K]
  {m n k j t u : ℕ} {e : V ≃ Fin m} {s : Traverse.Entry V K}
  {F : Jobs V K k} {r : Axis V} {D : Finset (Fin m)}
  {X : Square K m k} {R : Rect K k m} {Y : Sq K m} {q : V → ℤ}
  {A : Polar.Change (Fin m) K} {v : Reform.Archive K k m}
  {policy : Policy} {x y : Traverse.State V K} {h i l : V}
  {w : Traverse.View V K} {d : ℤ} {a b c p : ℕ} {es : List (Traverse.Entry V K)}
  {α β : Fin k} {f g : Fin m}



open Sectional
variable {C : Fin m → Prop} {J : Finset V} {A₁ A₂ : Polar.Change (Fin m) K}

open Material
variable {G : Sq K (m+n)} {Z : Grid (Fin m) (Fin n) K} {w₀ u₀ : Fin n}
  {Z₀ : Square K m k} {B : Matrix V V K}

open Pulse
variable {T : Twig V K} {O : Bin V K} {P : Book V K} {M : Polar.Change V K}
  {j₀ i₀ : V}

open Emit

def gridAdd (X Y : Sq K n) := Pulse.fill (ordinal n) (ordinal n) fun i j => do
  let a ← Pulse.cell X i j
  let b ← Pulse.cell Y i j
  fadd a b

theorem gridAdd_val (X Y : Sq K n) : (gridAdd X Y).val = X+Y := rfl

theorem gridAdd_time (X Y : Sq K n) : (gridAdd X Y).time ≤ 40*(n+1)^2 := by
  unfold gridAdd
  refine (fill_time _ _ (n:=20) (fun _ _ => by simp [fadd])).trans ?_
  rw [ordinal_len]
  nlinarith

variable [DecidableEq K]

def augment (r : Axis V) (e : V ≃ Fin m) (x : Traverse.State V K) (G : Sq K (m+n)) := do
  let B ← Route.load r x
  let H ← Stream.seed n e B
  gridAdd G H

omit [Fintype V] in
theorem augment_val (r : Axis V) (e : V ≃ Fin m) (x : Traverse.State V K) (G : Sq K (m+n)) :
    (augment r e x G).val = Trial.overlay G (Stream.root e (roots x)) := by
  simp only [augment,bind_val,load_val,gridAdd_val]
  have v : Pending.decode (G+(Stream.seed n e (roots x)).val) =
      Pending.decode (Trial.overlay G (Stream.root e (roots x))) := by
    rw [Pending.decode_add,seed_decode,Trial.overlay_decode]
  ext i j
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective j
  exact congrArg (fun A => A i j) v

omit [Fintype V] in
theorem augment_time (r : Axis V) (e : V ≃ Fin m) (x : Traverse.State V K) (G : Sq K (m+n)) :
    (augment r e x G).time ≤ 190*(r.len+m+n+1)^2 := by
  simp only [augment,bind_time,bind_val,load_val]
  have t := load_time r x
  have u := seed_time n e (roots x)
  have w := gridAdd_time G (Stream.seed n e (roots x)).val
  have h := Nat.pow_le_pow_left (show r.len+1 ≤ r.len+m+n+1 by omega) 2
  have j := Nat.pow_le_pow_left (show m+n+1 ≤ r.len+m+n+1 by omega) 2
  have f := Nat.pow_le_pow_left (show 1 ≤ r.len+m+n+1 by omega) 2
  omega


end
end FastLDMI.Tier.Route
