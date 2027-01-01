import FastLDMI.Blocking.ReplayRun
import FastLDMI.Blocking.ReplayCorrect

/-! Extract one packet by replaying only retained tracks. -/
namespace FastLDMI.Blocking.Regions
open LDMI HI Finset Frozen
noncomputable section

variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
  {F : Frozen T I R K} {d : ℕ} {t : Finset T} {s : Finset I}
  {P : Finset (Finset (V T I R))} {C D H : Finset (V T I R)}
  {x y i j : V T I R} {a : R} {b : I}

variable [Field K] [Fintype T] [Fintype I] [Fintype R] {M : Mat (Axes T I) K}
variable {u : Family T I R K}


open Layers MM Emit Blocking.Replay

variable {n h : ℕ} {l : Ladder (V T I R) (Fin n)} {p : Places (Fin n) (V T I R)}
    {G : Records (Fin n) K} {v : Fin n → Word (V T I R) K}
    {claim : Fin n → Finset I} {L : List (Shelf (Fin n) (V T I R) K)} {o : Fin n}
    {tag : Fin n → Option (V T I R × ℕ)} {out : Fin n → Option (Fin n)}
    {items : Fin n → List I} {m : Fin n → Fin n}
    {e : Entry (Fin n) (V T I R) K}

def certifyRun (m : Fin n → Fin n) (tag : Fin n → Option (V T I R × ℕ))
    (out : Fin n → Option (Fin n)) (items : Fin n → List I)
    (e : Entry (Fin n) (V T I R) K) : Result (Voucher T I R K) :=
  let v := replay m tag out items e.2
  let c := Seq.count v.value
  ⟨(c.value,e.1,v.value),1+5+v.cost+1+c.cost+1+2+2⟩

def certifyPacket (m : Fin n → Fin n) (tag : Fin n → Option (V T I R × ℕ))
    (out : Fin n → Option (Fin n)) (items : Fin n → List I)
    (L : List (Shelf (Fin n) (V T I R) K)) : Result (Packet T I R K) :=
  let w := Seq.stitch (fun s => ⟨s.2,1⟩) L
  let r := Seq.maps (certifyRun m tag out items) w.value
  ⟨r.value,1+w.cost+5+r.cost⟩

omit [Field K] [Fintype T] [Fintype I] [Fintype R]
    [DecidableEq T] [DecidableEq I] [DecidableEq R] in
theorem certifyRun_eq :
    (certifyRun m tag out items e).value =
      certify (recover tag out items ∘ rewind m) e := by
  obtain ⟨x,_⟩ := replay_spec m tag out items e.2
  simp only [certifyRun,Seq.count_eq,x,certify,Function.comp_apply]

namespace Capsule
variable (r : Capsule M F d P H u l p G v claim a o h)
    (rack : Rack G o v (G.g o) (height G o h) L)
    (rp : Replay l G claim L (recover tag out items ∘ rewind m))
include r rack rp

theorem certify_le (z : e ∈ Inventory L) :
    (certifyRun m tag out items e).cost ≤ 26*(1+d)*Sparse.Step.fee n := by
  obtain ⟨_,_,_,l,q,_⟩ := r.entry rack z
  have w := rp.nodup _ z
  have y := rp.agrees _ z
  have k := List.toFinset_card_of_nodup w
  rw [y] at k
  obtain ⟨v,c⟩ := replay_spec m tag out items e.2
  simp only [Function.comp_apply] at k
  simp only [certifyRun,Seq.count_eq,v]
  have hp := Sparse.fee_ge n
  have le : 1+e.2.1.length+e.2.2.length ≤ 2*(1+d) := by omega
  have := Nat.mul_le_mul_right (Sparse.Step.fee n) le
  have := Nat.mul_le_mul_left d hp
  nlinarith

theorem certify_spec :
    let z := certifyPacket m tag out items L
    Offers d (insert H P) (renew F d P u H a) (tip a) z.value ∧
    z.cost ≤ 30*((d+1)*(H.card+1))*Sparse.Step.fee n := by
  obtain ⟨x,y⟩ := Seq.stitch_le (T:=1) (fun s => ⟨s.2,1⟩) L Prod.snd
    (fun _ => rfl) (fun _ => le_rfl)
  obtain ⟨f,c⟩ := Seq.maps_spec (certifyRun m tag out items) (Inventory L)
    (certify (recover tag out items ∘ rewind m)) (fun _ => 26*(1+d)*Sparse.Step.fee n)
    (fun _ => certifyRun_eq) (fun _ i => r.certify_le rack rp i)
  rw [Forest.tally_const] at c
  have z := r.items rack
  have b := rack.length.le.trans r.budget
  have h := Sparse.fee_ge n
  replace c := c.trans (show _ ≤ 3+9*H.card+26*(1+d)*Sparse.Step.fee n*H.card from by gcongr)
  change _ ≤ 3+(11+1)*L.length+8*(Inventory L).length at y
  have t := Nat.mul_le_mul_left d h
  have t' := Nat.mul_le_mul_left H.card h
  simp only [certifyPacket,x]
  change Offers _ _ _ _ (Seq.maps _ (Inventory L)).value ∧ _
  rw [f]
  exact ⟨r.packet rack rp,by nlinarith⟩

end Capsule
end
end FastLDMI.Blocking.Regions
