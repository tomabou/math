import FastLDMI.Tier.Surface.Start

/-! # The materialized cut and the charged journal after every small branch -/

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Tier.Surface
open Contact Forced Visible Pass Arbor Traverse Stream Focus Polar Polar.Frontier Pulse MM MM.Schur Material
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
  {Y₀ Y₁ Y₂ P Q L₀ L₁ E₀ : Sq K m}
  {v : Visible.Inputs K m k} {c : Fin m → Prop} {J : Matrix (Fin m) (Fin m) (Option K)}


variable [DecidableEq K]

def run (t : Policy) (r : Axis V) (e : V ≃ Fin m) (D : Finset (Fin m))
    (F : Jobs V K k) (o : Adapt.Output K k m) (v : Visible.Inputs K m k) := do
  let p ← start t r e D F v
  let q ← free t r e D F o p
  bound t r e D F o q

def price (t : Policy) (e : V ≃ Fin m) (D : Finset (Fin m))
    (F : Jobs V K k) (o : Adapt.Output K k m) :=
  112*(m+1)^2 + fee t m k + 1 + (fee t m k + 1 +
    Pass.fee m (live t e D F) (fullFee t o))

theorem run_spec (d : Regular t F) (c : Visible.Correct z r e D R X v)
    (g : Sound z e D o) :
    (run t r e D F o v).val = cut t e F o (Contact.initial t r e D F v) ∧
      (run t r e D F o v).time ≤ price t e D F o := by
  obtain ⟨p,a,w⟩ := start_spec d c
  obtain ⟨q,u,b⟩ := free_spec t r e D F o a
  obtain ⟨x,y⟩ := bound_spec t r e D F o u
  simp only [run,price,bind_val,bind_time,p,q,x]
  exact ⟨warm_eq d g c,by omega⟩

variable {d : Bank} {ε C : ℝ} {u₀ M₀ : ℕ}

def contacts (d : Bank) (H : ℕ) (t : Policy) (r : Axis V) (e : V ≃ Fin m)
    (D : Finset (Fin m)) (F : Jobs V K k) (o : Adapt.Output K k m)
    (v : Visible.Inputs K m k) := do
  let p ← run t r e D F o v
  Contact.measure d H t r e F o p

def total (C ε : ℝ) (u : ℕ) (t : Policy) (e : V ≃ Fin m) (D : Finset (Fin m))
    (F : Jobs V K k) (o : Adapt.Output K k m) :=
  price t e D F o + 1 + Contact.fee C ε m u

theorem contacts_spec (b : Regular t F) (c : Visible.Correct z r e D R X v)
    (g : Sound z e D o) (w : Sweep.Regime d ε C H m u₀ M₀)
    (u : ∀ α, Packed e (F α)) (h : (upperZone t e F).Bounded H) (s : k ≤ m) :
    let p := contacts d H t r e D F o v
    p.val = (canonical o (Contact.initial t r e D F v) (Reform.zones e F)).contacts ∧
      p.time ≤ total C ε u₀ t e D F o := by
  obtain ⟨x,y⟩ := run_spec b c g
  have a : Alt (Contact.initial t r e D F v) := alt_neg c.projection.alt
  obtain ⟨q,v⟩ := measure_spec g w b r u h s a
  simp only [contacts,total,bind_time,bind_val,x]
  exact ⟨q,by omega⟩

end
end FastLDMI.Tier.Surface
