import FastLDMI.Tier.Contact.Height

/-! # Decide the large flags and retain their hub vectors -/

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Tier.Contact
open Forced Visible Pass Arbor Traverse Stream Focus Polar Polar.Frontier Pulse MM MM.Schur Material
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


open TimeSplit

def flags (r : Axis V) (t : Policy) (F : Jobs V K k) :=
  tab (ordinal k) fun α => do
    let s ← Pulse.read F α
    Focus.testBig r t s

def signals (t : Policy) (F : Jobs V K k) := fun α => decide (high t F α)

omit [Fintype V] [Field K] in
theorem flags_val (r : Axis V) (t : Policy) (F : Jobs V K k) :
    (flags r t F).val = signals t F := by
  ext α
  apply Bool.eq_iff_iff.mpr
  simp [flags,tab_val,bind_val,Pulse.read,Focus.testBig_val,signals,Pass.high]

omit [Fintype V] [Field K] in
theorem flags_time (r : Axis V) (t : Policy) (F : Jobs V K k) :
    (flags r t F).time ≤ 4+k*(28+r.len*17) := by
  refine (tab_le (ordinal k) (n:=24+r.len*17) ?_).trans ?_
  · intro α
    simp only [bind_time,Pulse.read]
    have := Focus.testBig_time r t (F α); omega
  rw [ordinal_len,show 24+r.len*17+4 = 28+r.len*17 by omega]

def oldHubs (o : Adapt.Output K k m) := do
  let s ← ref o.step
  tab (ordinal k) fun α => do
    let a ← Pulse.read s α
    ref a.hub

def vectors (f : Fin k → Bool) (o : Adapt.Output K k m) := do
  let s ← ref o.step
  let z ← tab (ordinal m) fun _ => ref (0 : K)
  let u ← tab (ordinal k) fun α => do
    let b ← Pulse.read f α
    test b (fun _ => do
      let a ← Pulse.read s α
      ref a.rho) (fun _ => ref z)
  ref (Matrix.of u)

section
omit [Fintype V] [DecidableEq V]

theorem oldHubs_val (o : Adapt.Output K k m) : (oldHubs o).val = o.hub := rfl

theorem oldHubs_time (o : Adapt.Output K k m) : (oldHubs o).time ≤ 6+k*9 := by
  rw [oldHubs,bind_time,ref_val,ref_time]
  have v := tab_le (ordinal k) (p:=fun α => do let a ← Pulse.read o.step α; ref a.hub)
    (n:=5) (fun _ => le_rfl)
  rw [ordinal_len] at v
  omega

theorem vectors_val (t : Policy) (F : Jobs V K k) (o : Adapt.Output K k m) :
    (vectors (signals t F) o).val = upperRho t F o := by
  ext α i
  simp [vectors,bind_val,tab_val,Pulse.read,test_val,signals,upperRho,Adapt.Output.rho]
  rfl

theorem vectors_time (f : Fin k → Bool) (o : Adapt.Output K k m) :
    (vectors f o).time ≤ 14+m*5+k*18 := by
  have s := tab_le (ordinal m) (p:=fun _ => ref (0:K)) (n:=1) (fun _ => le_rfl)
  have u := tab_le (ordinal k) (n:=14) (p:=fun α => do
    let b ← Pulse.read f α
    test b (fun _ => do
      let a ← Pulse.read o.step α
      ref a.rho) (fun _ => ref (fun _ : Fin m => (0:K)))) (by
        intro α; simp only [bind_time,Pulse.read,test_time,ref_time]; split <;> decide)
  rw [ordinal_len] at s u
  simp only [vectors,bind_time,ref_val,tab_val,ref_time]
  omega
end

end
end FastLDMI.Tier.Contact
