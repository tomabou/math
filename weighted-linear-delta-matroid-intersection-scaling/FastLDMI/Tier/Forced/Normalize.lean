import FastLDMI.Tier.Forced.Cells

/-! # Normalize at a prescribed feasible hub -/

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Tier.Forced
open Visible Pass Arbor Traverse Stream Focus Polar Polar.Frontier Pulse MM MM.Schur Material
open Emit (ordinal ordinal_len)
noncomputable section
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K]
  {a b p q m n k H : ℕ} {x y : Traverse.State V K} {t : Policy}
  {r : Axis V} {s s' : Traverse.Entry V K} {e : V ≃ Fin m}
  {es : List (Traverse.Entry V K)} {F : Jobs V K k}
  {α β : Fin k} {i j h : Fin m} {u w : Fin n}
  {A B : Sq K (m+n)} {G L : Square K m k}
  {D : Finset (Fin m)} {Z : Finset V}
  {z : Route.Locus t F} {M : Sq K m} {R : Matrix V V K}
  {X Y : Square K m k} {W : Rect K k m}
  {o : Adapt.Output K k m} {s₀ : Adapt.Stage K m}
  {f : Fin m → K} {q₀ : Fin m → ℤ}


open Adapt
variable [DecidableEq K]

def scale (x : Fin m → K) (c : K) (j : Fin m) := do
  let y ← Pulse.read x j
  fmul c y

def normalizeAt (x : Fin m → K) (q : Fin m → ℤ) (h : Fin m) (z : Flags m) (l : ℤ) := do
  let y ← tab (ordinal m) (clipped x q h l)
  let u ← Pulse.read y h
  let c ← finv u
  let f ← tab (ordinal m) (scale y c)
  let r ← tab (ordinal m) (offset f h)
  let b ← invoke (gather z (List.finRange m))
  let i ← ref b.items
  let q' ← tab (ordinal m) (raise q h z l)
  let s ← ref (Adapt.Stage.mk h y f r q l z i)
  Pulse.join s q'

omit [DecidableEq K] in
theorem divided_at (x : Fin m → K) (h : Fin m) :
    (tab (ordinal m) (scale x (x h)⁻¹)).val = divided h x := rfl

theorem normalizeAt_val (p : Pivots q₀ f h) (z : Flags m) (l : ℤ) :
    let v := (normalizeAt f q₀ h z l).val
    Adapt.AtRow true f q₀ z l v.1 ∧ v.2 = v.1.pay q₀ ∧ v.1.hub = h := by
  have u : (tab (ordinal m) (clipped f q₀ h l)).val = selected true q₀ h l f :=
    funext fun j => clipped_val _ _ _ _ _
  simp only [normalizeAt,bind_val,u,Pulse.read,finv_val,divided_at,invoke_val,
    (gather_spec ..).1,ref_val,Pulse.join]
  refine ⟨⟨⟨selected_pivot true l p,rfl,funext (offset_val _ _),rfl⟩,rfl,p,rfl,rfl,rfl⟩,?_,trivial⟩
  ext i; simp [tab_val,Adapt.Stage.pay_apply,raise,Pulse.read,Pulse.equal,test_val,intAdd,intSub,grow]

theorem normalizeAt_time (x : Fin m → K) (q : Fin m → ℤ) (h : Fin m) (z : Flags m) (l : ℤ) :
    (normalizeAt x q h z l).time ≤ 64+m*108 := by
  let y := (tab (ordinal m) (clipped x q h l)).val
  let c := (finv (y h)).val
  let f := (tab (ordinal m) (scale y c)).val
  have u := tab_le (ordinal m) (clipped_time x q h l)
  have v := finv_le (y h)
  have w := tab_le (ordinal m) (p:=scale y c) (n:=7) (fun _ => le_rfl)
  have g := tab_le (ordinal m) (offset_time f h)
  have t := tab_le (ordinal m) (raise_time q h z l)
  rw [ordinal_len] at u w g t
  simp only [normalizeAt,bind_time,Pulse.read,invoke_time,(gather_spec ..).2,
    List.length_finRange,ref_time,Pulse.join]
  unfold f c y at *
  omega

end
end FastLDMI.Tier.Forced
