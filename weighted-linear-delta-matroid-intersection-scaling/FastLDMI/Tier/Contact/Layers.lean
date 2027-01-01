import FastLDMI.Tier.Contact.Marks

/-! # Pack the masked large-branch geometry and the full meeting geometry -/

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

def zones (e : V ≃ Fin m) (F : Jobs V K k) := do
  let g ← ref e.symm
  let a ← Reform.extract F
  Redo.zones g a

def along (b : Fin k → Bool) (Z : Zones k m) := do
  let z ← tab (ordinal m) fun _ => ref false
  tab (ordinal k) fun α => do
    let f ← Pulse.read b α
    test f (fun _ => Pulse.read Z α) (fun _ => ref z)

def quiet (k : ℕ) := tab (ordinal k) fun _ => ref false

def layers (b : Fin k → Bool) (Z : Zones k m) (o : Adapt.Output K k m) := do
  let R ← vectors b o
  let W ← along b Z
  let f ← quiet k
  ref (Sweep.Scheme.mk R W f)

section
omit [Fintype V] [Field K]

theorem zones_val (e : V ≃ Fin m) (F : Jobs V K k) :
    (zones e F).val = Reform.zones e F := rfl

theorem zones_time (e : V ≃ Fin m) (F : Jobs V K k) :
    (zones e F).time ≤ 11+k*9+k*(14+m*11) := by
  have a := Reform.extract_time F
  have b := Redo.zones_time e.symm (Reform.items F)
  simp only [zones,bind_time,ref_time,ref_val,Reform.extract_val]
  omega

theorem along_val (t : Policy) (e : V ≃ Fin m) (F : Jobs V K k) :
    (along (signals t F) (Reform.zones e F)).val = upperZone t e F := by
  simp [along,tab_val,bind_val,ref_val,test_val,signals,Pulse.read,upperZone]
  rfl

omit [DecidableEq V] in
theorem quiet_time (k : ℕ) : (quiet k).time ≤ 4+k*5 :=
  (tab_le (ordinal k) (p:=fun _ => ref false) (n:=1) (fun _ => le_rfl)).trans
    (by rw [ordinal_len])

omit [DecidableEq V] in
theorem along_time (b : Fin k → Bool) (Z : Zones k m) :
    (along b Z).time ≤ 9+m*5+k*14 := by
  have v := tab_le (ordinal k) (p:=fun α => do
    let f ← Pulse.read b α
    test f (fun _ => Pulse.read Z α) (fun _ => ref (fun _ : Fin m => false)))
    (n:=10) (by intro α; simp only [bind_time,Pulse.read,test_time,ref_time]; split <;> decide)
  rw [ordinal_len] at v
  have u := quiet_time m
  unfold quiet at u
  simp only [along,bind_time,tab_val,ref_val]
  omega

end

omit [Fintype V] in
theorem layers_val (t : Policy) (e : V ≃ Fin m) (F : Jobs V K k) (o : Adapt.Output K k m) :
    (layers (signals t F) (Reform.zones e F) o).val = scheme t e F o := by
  simp only [layers,bind_val,ref_val,vectors_val,along_val]
  rfl

omit [Fintype V] [DecidableEq V] in
theorem layers_time (b : Fin k → Bool) (Z : Zones k m) (o : Adapt.Output K k m) :
    (layers b Z o).time ≤ 32+m*10+k*37 := by
  have a := quiet_time k
  have v := vectors_time b o
  have u := along_time b Z
  simp only [layers,bind_time,ref_time]
  omega

end
end FastLDMI.Tier.Contact
