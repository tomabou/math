import FastLDMI.Tier.Surface.Journal

/-! # Execute the paired local post-action and the full marked post-action -/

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


def load (o : Adapt.Output K k m) (α : Fin k) := do
  let a ← ref o.step
  let s ← Pulse.read a α
  let h ← ref s.hub
  let r ← ref s.rho
  let z ← tab (ordinal m) fun j => do
    let y ← Pulse.read r j
    fneg y
  Pulse.join h z

def localAct (e : V ≃ Fin m) (o : Adapt.Output K k m) (α : Fin k)
    (s : Traverse.Entry V K) (p : Contact.State K m) := do
  let P ← fst p
  let J ← snd p
  let H ← record e s P J
  let y ← load o α
  let h ← fst y
  let r ← snd y
  let v ← members e s
  let B ← Rectangular.apply (ordinal m) P h r v v
  Pulse.join B H

omit [Fintype V]

omit [DecidableEq V] in
theorem load_val (o : Adapt.Output K k m) (α : Fin k) :
    (load o α).val = (o.hub α,-o.rho α) := rfl

omit [DecidableEq V] in
theorem load_time (o : Adapt.Output K k m) (α : Fin k) :
    (load o α).time ≤ 19+m*10 := by
  have v := tab_le (ordinal m) (p:=fun j => do let y ← Pulse.read (o.step α).rho j; fneg y)
    (n:=6) (fun _ => le_rfl)
  rw [ordinal_len] at v
  simp only [load,bind_time,ref_val,ref_time,Pulse.read,Pulse.join]
  simp only [Pulse.read] at v
  omega

theorem localAct_val (e : V ≃ Fin m) (F : Jobs V K k) (o : Adapt.Output K k m) (α : Fin k)
    {p : Contact.State K m} (a : Alt p.1) :
    (localAct e o α (F α) p).val = localNote e F o α p := by
  simp only [localAct,bind_val,fst,snd,record_val e F α,load_val,Pulse.join,
    located_val e F α a]
  rfl

theorem localAct_time (e : V ≃ Fin m) (F : Jobs V K k) (o : Adapt.Output K k m)
    (u : tiny t F α) (p : Contact.State K m) :
    (localAct e o α (F α) p).time ≤ localFee m t.threshold := by
  have v := load_time o α
  have b := members_time e (F α)
  have w := record_time e (F α) p.1 p.2
  have q := Rectangular.apply_time (ordinal m) p.1 (o.hub α) (-o.rho α)
    (members e (F α)).val (members e (F α)).val
  rw [ordinal_len,members_len] at q
  simp only [localAct,bind_time,fst,snd,Pulse.join,load_val]
  have h : (F α).item.scope.card < t.threshold := lt_of_not_ge u
  unfold localFee
  nlinarith

end
end FastLDMI.Tier.Surface
