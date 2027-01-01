import FastLDMI.Tier.Surface.After

/-! # Marked actions are charged to the sparse fan support -/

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

def fullAct (e : V ≃ Fin m) (o : Adapt.Output K k m) (α : Fin k)
    (s : Traverse.Entry V K) (p : Contact.State K m) := do
  let P ← fst p
  let J ← snd p
  let H ← record e s P J
  let y ← load o α
  let h ← fst y
  let r ← snd y
  let B ← Rectangular.total (ordinal m) P h r
  Pulse.join B H

def fullFee (t : Policy) (o : Adapt.Output K k m) (α : Fin k) :=
  localFee m t.threshold + 80*(m+1)*Rectangular.weight (-o.rho α)

omit [Fintype V]

theorem fullAct_val (e : V ≃ Fin m) (F : Jobs V K k) (o : Adapt.Output K k m) (α : Fin k)
    {p : Contact.State K m} (a : Alt p.1) :
    (fullAct e o α (F α) p).val = note e F o α p := by
  simp only [fullAct,bind_val,fst,snd,record_val e F α,load_val,Pulse.join,
    Rectangular.total_eq _ a]
  rfl

theorem fullAct_time (e : V ≃ Fin m) (F : Jobs V K k) (o : Adapt.Output K k m)
    (u : tiny t F α) (p : Contact.State K m) :
    (fullAct e o α (F α) p).time ≤ fullFee t o α := by
  have v := load_time o α
  have w := record_time e (F α) p.1 p.2
  have q := Rectangular.total_time (ordinal m) p.1 (o.hub α) (-o.rho α)
  rw [ordinal_len] at q
  simp only [fullAct,bind_time,fst,snd,Pulse.join,load_val]
  have h : (F α).item.scope.card < t.threshold := lt_of_not_ge u
  unfold fullFee localFee
  nlinarith

end
end FastLDMI.Tier.Surface
