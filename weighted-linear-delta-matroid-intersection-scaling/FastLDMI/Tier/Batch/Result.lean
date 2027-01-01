import FastLDMI.Tier.Batch.Seal

/-! # Plain and previously sealed components take the same batch update -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Batch
open Polar Bundle Arbor Polar.Frontier Pulse
noncomputable section

variable {V K : Type} [Field K] [DecidableEq V] {h i j : V}


variable {x : Deck V K} {v : Frame V K} {F : Draft V K}
  {Y : Bin V K} {q : V → ℤ} {f : V → K} {l : ℤ}
  {b : Bed V K} {c : V → Twig V K} {P P₀ P₁ : Book V K}
  {M N A O : Polar.Change V K} {w : Disk V K}

variable [Fintype V] [DecidableEq K]

def mute (P : Book V K) : Book V K := {P with visible := fun _ => False}

omit [Fintype V] in
theorem rollup_val (d : Axis V) (x : Deck V K) :
    (rollup d x).val =
      (putPackets d x (gather d x).val (build d x (gather d x).val).val).val := by
  simp only [rollup,bind_val]

omit [Fintype V] in
theorem rollup_owner (d : Axis V) (p : x.part h i) (a : h ∉ x.roots) :
    (rollup d x).val.1.owner i = none := by
  rw [rollup_val]
  exact putPackets_none d p (gather_none (x:=x) d a)

theorem rollup_stored (d : Axis V) (a : h ∈ x.roots)
    (n : x.nodes h = .fork l f b c)
    (old : Stored P (x.bins h) (x.part h) h x.q M (x.nodes h))
    (upd : Update (x.part h) h (x.next h) P P₁ x.q q)
    (s : Switch (x.part h) h (x.next h) M O)
    (g : LegalContact (x.part h) q x.H)
    {T : Polar.Change V K} (r : ActContact (x.part h) O T x.H) :
    Stored P₁ (rollup d x).val.1 (x.part h) (x.next h) q T
      ((rollup d x).val.2 (x.next h)) := by
  obtain ⟨v,m,L,P₀,A,N,w⟩ := gather_frame (x:=x) (h:=h) (P:=P) (P₁:=mute P) d a n old
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => id)
  have y : Update (x.part h) h (x.next h) (mute P) P₁ x.q q := by
    exact ⟨upd.center,upd.same,upd.payment,upd.hidden,upd.offset,upd.price⟩
  have u := build_file (x:=x) (h:=h) d m w y s g r
  let z := (build d x (gather d x).val).val
  rw [rollup_val,putPackets_node d upd.center m,L]
  exact u.stored (Z := (putPackets d x (gather d x).val z).val.1)
    (fun _ p => putPackets_owner (z:=z) d p m)
    (putPackets_read (z:=z) d upd.center m) (putPackets_under (z:=z) d upd.center m)
    v.disk.low.toBed v.disk.low.nodes

omit [Fintype V] in
theorem rollup_guard (d : Axis V) (a : h ∈ x.roots)
    (n : x.nodes h = .fork l f b c)
    (old : Stored P (x.bins h) (x.part h) h x.q M (x.nodes h))
    (p : x.part h (x.next h)) {θ : ℤ} (lt : θ < l) :
    Guard (rollup d x).val.1 (x.part h) (x.next h)
      ((rollup d x).val.2 (x.next h)) θ := by
  obtain ⟨v,m,L,_⟩ := gather_frame (x:=x) (h:=h) (P:=P) (P₁:=mute P) d a n old
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => id)
  let z := (build d x (gather d x).val).val
  rw [rollup_val,putPackets_node d p m,L]
  have e : ∀ i, x.part h i → (putPackets d x (gather d x).val z).val.1.owner i =
      some (x.next h) := fun _ r => putPackets_owner (z:=z) d r m
  rw [Guard,if_pos (show Pinned _ (x.part h) (x.next h) from e)]
  exact lt

end
end FastLDMI.Tier.Batch
