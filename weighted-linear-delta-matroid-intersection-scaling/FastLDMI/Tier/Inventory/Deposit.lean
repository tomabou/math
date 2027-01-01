import FastLDMI.Tier.Inventory.Widths

/-!
# A deposit for each installed packet

A previously held component retains its underlying reserve while the
current packet gains at most one column. A newly hidden component
also requires one header and one square of local entries.
-/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Inventory
open Polar Arbor Batch
noncomputable section

variable {V K U : Type} [DecidableEq V] [Fintype V]
  {C D L R : V → Prop} {Y Z : Bin V K} {d : Disk V K}
  {i j h : V} {m a b p q : ℕ}

variable {x : Deck V K} {v : Frame V K} {F : Draft V K} {r : Axis V}
    {n : ℕ} {e : V ≃ Fin n}

variable [Field K] [DecidableEq K]
    {P : Book V K} {M : Polar.Change V K} {l : ℤ}
    {s : V → K} {B : Bed V K} {u : V → Twig V K}


theorem available (r : Axis V) (y : h ∈ x.roots) (p : x.nodes h = .fork l s B u)
    (z : Stored P (x.bins h) (x.part h) h x.q M (x.nodes h))
    (k : Account m (x.bins h) (x.part h) a b) :
    ∃ v, (gather r x).val h = some v ∧ ∃ c d,
      Account m v.under (x.part h) c d ∧ c + width (x.part h) (v.collect h) ≤ a ∧ d ≤ b := by
  rw [start_fork r y p,Batch.visit,Pulse.bind_val,Pulse.test_val]
  split
  · rename_i pin
    have w : Pinned (x.bins h) (x.part h) h := (detect_correct ..).mp pin
    obtain ⟨d,P₀,A,N,t,f⟩ := z.separate p w
    obtain ⟨_,c,e,k₀,i,j⟩ := k.redeem t.center w t.entry
    rw [reuse_val t.entry]
    refine ⟨_,rfl,c,e,k₀,?_,by omega⟩
    change c + width (x.part h) d ≤ a
    omega
  let v : Frame V K := ⟨freshDisk h x.q l s ⟨B,u⟩,none,x.bins h,l⟩
  have q : (newFrame h x.q (l,s,B,u) (x.bins h) 1 0 ∅).val = v := rfl
  refine ⟨v,?_,a,b,k,?_,le_rfl⟩
  · rw [Pulse.bind_val,q]; rfl
  rw [width_zero (show (v.collect h).history = ∅ from rfl),Nat.add_zero]

theorem deposit (r : Axis V) (y : h ∈ x.roots) (p : x.nodes h = .fork l s B u)
    (z : Stored P (x.bins h) (x.part h) h x.q M (x.nodes h))
    (k : Account m (x.bins h) (x.part h) a b)
    (large : m ≤ size (x.part h)) (t : x.part h (x.next h)) :
    ∃ c d, Account m (rollup r x).val.1 (x.part h) c d ∧
      c ≤ a+2 ∧ d ≤ b+(size (x.part h))^2 := by
  obtain ⟨v,u,c,d,z,w,k⟩ := available r y p z k
  have g := width_step r x u t
  let H := (build r x (gather r x).val).val
  let Z := (putPackets r x (gather r x).val H).val.1
  have a : Pinned Z (x.part h) (x.next h) :=
    fun _ b => putPackets_owner (z:=H) r b u
  have f : Account m (Z.under (x.next h)) (x.part h) c d := by
    rw [putPackets_under (z:=H) r t u]; exact z
  rw [rollup_val]
  exact ⟨_,_,.keep t a (putPackets_read (z:=H) r t u) large f,by unfold H; omega,by omega⟩

theorem withdrawal (r : Axis V) (y : h ∈ x.roots) (p : x.nodes h = .fork l s B u)
    (z : Stored P (x.bins h) (x.part h) h x.q M (x.nodes h))
    (k : Account m (x.bins h) (x.part h) a b)
    (pin : Pinned (x.bins h) (x.part h) h) :
    ∃ v, (Emit.fetchFrame r x h).val = some v ∧ v.length = l ∧
      (∃ P₀ A N, File P P₀ v.under (x.part h) h x.q M l (v.collect h) A N) ∧
      m ≤ size (x.part h) ∧ ∃ c d, Account m v.under (x.part h) c d ∧
        a = c+1+width (x.part h) (v.collect h) ∧ b = d+(size (x.part h))^2 := by
  obtain ⟨d,P₀,A,N,t,f⟩ := z.separate p pin
  obtain ⟨w,c,e,v,i,j⟩ := k.redeem t.center pin t.entry
  exact ⟨_,Emit.fetchFrame_val r y p pin t.entry,rfl,⟨P₀,A,N,t.file f⟩,w,c,e,v,i,j⟩
end
end FastLDMI.Tier.Inventory
