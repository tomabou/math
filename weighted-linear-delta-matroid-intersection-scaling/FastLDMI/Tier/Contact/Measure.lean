import FastLDMI.Tier.Contact.Layers

/-! # Apply the large sweep and prefer stored measurements -/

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

def run (d : Bank) (H : ℕ) (t : Policy) (r : Axis V) (e : V ≃ Fin m) (F : Jobs V K k)
    (o : Adapt.Output K k m) (A : Sq K m) := do
  let Z ← zones e F
  let b ← flags r t F
  let S ← layers b Z o
  let h ← oldHubs o
  invoke (Sweep.run d H S h Z A)

def merge (J : Record K m) (U : Sweep.Tables K k m) := do
  let A ← ref U.contacts
  fill (ordinal m) (ordinal m) fun i j => do
    let x ← Pulse.cell J i j
    Pulse.cases x (fun _ => Pulse.cell A i j) ref

def measure (d : Bank) (H : ℕ) (t : Policy) (r : Axis V) (e : V ≃ Fin m) (F : Jobs V K k)
    (o : Adapt.Output K k m) (p : Contact.State K m) := do
  let A ← fst p
  let J ← snd p
  let U ← run d H t r e F o A
  merge J U

section
omit [Fintype V] [DecidableEq V] [Field K]

theorem merge_val (J : Record K m) (U : Sweep.Tables K k m) :
    (merge J U).val = merged J U.contacts := by
  ext i j
  simp only [merge,bind_val,ref_val,fill_val,Matrix.of_apply,cell_val,cases_val,merged]
  cases J i j <;> rfl

theorem merge_time (J : Record K m) (U : Sweep.Tables K k m) :
    (merge J U).time ≤ 8+m*(8+m*24) := by
  rw [merge,bind_time,ref_val,ref_time]
  have v := fill_time (ordinal m) (ordinal m) (p:=fun i j => do
    let x ← Pulse.cell J i j
    Pulse.cases x (fun _ => Pulse.cell U.contacts i j) ref)
    (n:=20) (by intro i j; simp only [bind_time,cell_time,cases_time,ref_time]; split <;> decide)
  rw [ordinal_len,show 20+4 = 24 by decide] at v; omega

end

variable {d : Bank} {ε C : ℝ} {u₀ M₀ : ℕ}

def fee (C ε : ℝ) (m u : ℕ) := 256*(m+1)^2 + Sweep.charge C ε m*m^2*u

theorem run_spec (g : Sound z e D o) (w : Sweep.Regime d ε C H m u₀ M₀)
    (r : Axis V) (u : ∀ α, Packed e (F α)) (h : (upperZone t e F).Bounded H)
    (s : k ≤ m) (A : Sq K m) :
    (run d H t r e F o A).Ensures
      (Sweep.Correct (scheme t e F o) o.hub (Reform.zones e F) A)
      (192*(m+1)^2 + Sweep.charge C ε m*m^2*u₀) := by
  obtain ⟨y,v⟩ := Sweep.p4 w _ _ (Reform.zones e F) (g.good u h) s o.hub A
  change (Sweep.run d H (scheme t e F o) o.hub (Reform.zones e F) A).cost ≤ _ at v
  simp only [run,Ensures,bind_time,bind_val,zones_val,flags_val,layers_val,oldHubs_val,
    invoke_time,invoke_val]
  refine ⟨y,?_⟩
  have a := flags_time r t F
  rw [axis_length r e] at a
  have b := zones_time e F
  have c := layers_time (signals t F) (Reform.zones e F) o
  have f := oldHubs_time o
  nlinarith [Nat.mul_le_mul_right m s]

theorem measure_spec (g : Sound z e D o) (w : Sweep.Regime d ε C H m u₀ M₀)
    (v : Regular t F) (r : Axis V) (u : ∀ α, Packed e (F α))
    (h : (upperZone t e F).Bounded H) (s : k ≤ m) (a : Alt P) :
    let p := measure d H t r e F o (cut t e F o P)
    p.val = (canonical o P (Reform.zones e F)).contacts ∧ p.time ≤ fee C ε m u₀ := by
  obtain ⟨q,c⟩ := run_spec g w r u h s (cut t e F o P).1
  have y := merge_time (cut t e F o P).2 (run d H t r e F o (cut t e F o P).1).val
  simp only [measure,bind_val,bind_time,fst,snd,merge_val]
  refine ⟨merge_eq v g a q,?_⟩
  unfold fee
  nlinarith

end
end FastLDMI.Tier.Contact
