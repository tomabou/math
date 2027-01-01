import FastLDMI.Tier.Install.Replay

/-! # Writing the root matrix and exposing the rebuilt cache -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Install
open Polar Arbor Pulse Rewrite Traverse Sectional MM MM.Schur
noncomputable section
variable {V I K : Type} [DecidableEq V] [Fintype V] [Field K]
  {m n k : ℕ} {r : Axis V} {e : V ≃ Fin m} {i j h : V}
  {M B J L : Matrix V V K} {P : Book V K} {U : Store V K}
  {x : Traverse.State V K} {D : Finset V} {T : Finset (Fin m)} {θ : V → V}
  {F : Stream.Jobs V K k} {v : Reform.Archive K k m} {α : Fin k}
  {z : Bin V K} {b : Bed V K} {c : V → Twig V K}


def surface (r : Axis V) (u : Store V K) : Pulse (Store V K) := do
  let m ← ref u.m
  let q ← ref u.q
  let c ← ref u.nodes
  let H ← ref u.B
  let B ← Pulse.fill r r (Pulse.cell H)
  let b ← ref (Bed.mk m q B)
  ref (Store.mk b c)

omit [Fintype V] [DecidableEq V] in
theorem surface_val (r : Axis V) (u : Store V K) :
    (surface r u).val = u := by
  have b : (Pulse.fill r r (Pulse.cell u.B)).val = u.B := by
    ext i j; simp [fill_val]
  simp only [surface,bind_val,ref_val,b]

omit [Fintype V] [DecidableEq V] in
theorem surface_time (r : Axis V) (u : Store V K) :
    (surface r u).time ≤ 48*(r.len+1)^2 := by
  have y := fill_time r r (p:=Pulse.cell u.B) (n:=7) (fun i j => (cell_time ..).le)
  simp only [surface,bind_time,ref_time,ref_val]
  nlinarith

variable [DecidableEq K]

def sealed (r : Axis V) (mate : V → V) (x : Traverse.State V K)
    (e : V ≃ Fin m) (F : Stream.Jobs V K k) (v : Reform.Archive K k m)
    (D : Finset V) (θ : V → V) : Pulse (Bin V K × Store V K) := do
  let a ← ref v.log
  let J ← ref a.contacts
  let L ← ref a.contacts
  let A ← grid r e J false
  let B ← grid r e L false
  let s ← place r mate x D θ A B
  let Z ← fst s
  let u ← snd s
  let b ← play r e F v A u k le_rfl
  let c ← surface r b
  join Z c

theorem sealed_val (r : Axis V) (mate : V → V) (x : Traverse.State V K)
    (e : V ≃ Fin m) (F : Stream.Jobs V K k) (v : Reform.Archive K k m)
    (D : Finset V) (θ : V → V) :
    (sealed r mate x e F v D θ).val =
      (bin r x θ (incoming e v),rebuild r mate x e F v D θ) := by
  simp only [sealed,bind_val,ref_val,grid_val,Bool.false_eq_true,if_true,if_false]
  change ((do
      let s ← place r mate x D θ (v.log.contacts.submatrix e e) (incoming e v)
      let Z ← fst s
      let u ← snd s
      let b ← play r e F v (v.log.contacts.submatrix e e) u k le_rfl
      let c ← surface r b
      join Z c) : Pulse (Bin V K × Store V K)).val = _
  simp only [bind_val,Pulse.fst,Pulse.snd,place_val,play_val,surface_val]; rfl

theorem sealed_time (r : Axis V) (mate : V → V) (x : Traverse.State V K)
    (e : V ≃ Fin m) (F : Stream.Jobs V K k) (v : Reform.Archive K k m)
    (D : Finset V) (θ : V → V) (h : k ≤ r.len) :
    (sealed r mate x e F v D θ).time ≤ 3600*(r.len+1)^2 := by
  simp only [sealed,bind_time,bind_val,ref_val,ref_time,Pulse.fst,Pulse.snd,Pulse.join]
  have l := grid_time r e v.log.contacts false
  generalize (grid r e v.log.contacts false).val = A
  have p := place_time r mate x D θ A A
  generalize (place r mate x D θ A A).val = z
  have b := play_time r e F v A z.2 k le_rfl
  have c := surface_time r (play r e F v A z.2 k le_rfl).val
  nlinarith


end
end FastLDMI.Tier.Install
