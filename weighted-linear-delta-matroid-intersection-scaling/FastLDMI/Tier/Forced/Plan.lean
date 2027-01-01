import FastLDMI.Tier.Forced.Loop

/-! # The complete adaptive plan with fixed free fans -/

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


variable [DecidableEq K]

def plan (pos : 0 < m) (t : Policy) (r : Axis V) (e : V ≃ Fin m)
    (D : Finset (Fin m)) (F : Jobs V K k) (q : V → ℤ) (v : Visible.Inputs K m k) := do
  let W ← ref v.rows
  let L ← ref v.leaf
  let u ← Reform.feed e F q D W L
  let z ← ref u.zones
  let l ← ref u.lengths
  let p ← ref u.prices
  calculate pos t r e D F W z l p

def fee (m k H : ℕ) := 4+(96*(m+1)^2+1+(6+calcFee m k H))

theorem plan_spec (d : Regular t F) (w : Thin z)
    (u : Route.Candidate z r e R X D) (pos : 0 < m) (g : Reform.Geometry e F H)
    {v : Visible.Inputs K m k} (c : Visible.Correct z r e D R X v) :
    (plan pos t r e D F (z.stage 0).q v).Ensures
      (fun o => History z e D v.rows o k) (fee m k H) := by
  have p := calculate_spec c.answers d w u pos g
  have y := Reform.feed_time e F (z.stage 0).q D v.rows v.leaf g.size
  simp only [plan,fee,Ensures,bind_val,bind_time,ref_val,ref_time,Reform.feed_val,Reform.inputs]
  exact ⟨p.1,by have b := p.2; omega⟩

end
end FastLDMI.Tier.Forced
