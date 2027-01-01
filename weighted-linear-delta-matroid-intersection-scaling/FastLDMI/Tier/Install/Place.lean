import FastLDMI.Tier.Install.Grid

/-! # Directory, bank, labels and prices after the initial pivot -/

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

variable [DecidableEq K]


def place (r : Axis V) (mate : V → V) (x : Traverse.State V K)
    (D : Finset V) (θ : V → V) (A B : Matrix V V K) : Pulse (Bin V K × Store V K) := do
  let y ← directory r x θ B
  let Z ← fst y
  let a ← snd y
  let c ← pack r mate D x B a
  let g ← ref x.m
  let m ← marks r g θ
  let p ← ref x.q
  let q ← tick r p D
  let H ← View.attach m A
  let u ← ref (Bed.mk m q H)
  let t ← ref (Store.mk u c)
  join Z t

theorem place_val (r : Axis V) (mate : V → V) (x : Traverse.State V K)
    (D : Finset V) (θ : V → V) (e : V ≃ Fin m) (v : Reform.Archive K k m) :
    (place r mate x D θ (v.log.contacts.submatrix e e) (incoming e v)).val =
      (bin r x θ (incoming e v),launch r mate x e v D θ) := by
  simp only [place,bind_val,ref_val,directory_val,Pulse.fst,Pulse.snd,pack_val,marks_val,
    tick_val,View.attach_val]
  rfl

theorem place_time (r : Axis V) (mate : V → V) (x : Traverse.State V K)
    (D : Finset V) (θ : V → V) (A B : Matrix V V K) :
    (place r mate x D θ A B).time ≤ 3000*(r.len+1)^2 := by
  simp only [place,bind_time,bind_val,ref_time,ref_val,directory_val,Pulse.fst,Pulse.snd,
    View.attach_time,Pulse.join]
  have a := directory_time r x θ B
  have c := pack_time r mate D x B (held r x θ B)
  have d := marks_time r x.m θ
  have q := tick_time r x.q D
  nlinarith


end
end FastLDMI.Tier.Install
