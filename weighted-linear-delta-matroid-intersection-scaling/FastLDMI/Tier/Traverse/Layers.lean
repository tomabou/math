import FastLDMI.Tier.Traverse.Refresh

/-! # Reading one branch and copying its directory references -/

open Matrix Finset LDMI
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Traverse
open Polar Arbor Unroll Inventory Pulse
noncomputable section
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K]
  {P P₀ : Book V K} {M N A : Polar.Change V K} {Y Z : Bin V K}
  {i j h : V} {l : ℤ} {f : V → K} {B : Bed V K} {c : V → Twig V K}
  {a b p q : ℕ}

variable {x y : State V K} {t : Policy} {z : View V K}
  {r : Axis V} {D : Disk V K} {v : Batch.Frame V K} {s : Entry V K}

section
omit [Field K]

def replaceBank (r : Axis V) (w : Finset V) (Y Z : Bin V K) : Pulse (Bin V K) := do
  let a ← ref Y.owner
  let b ← ref Z.owner
  let c ← choose r w a b
  let p ← ref Y.read
  let q ← ref Z.read
  let t ← choose r w p q
  let f ← ref Y.under
  let g ← ref Z.under
  let v ← choose r w f g
  ref (.record c t v)

theorem replaceBank_val (r : Axis V) (x : State V K) (h : V) (Y : Bin V K) :
    (replaceBank r (covers x.toStripe h) Y x.bank).val = restoreBank x h Y := by
  simp only [replaceBank,bind_val,ref_val,choose_val,mem_covers,restoreBank]

omit [Fintype V] in
theorem replaceBank_time (r : Axis V) (w : Finset V) (Y Z : Bin V K) :
    (replaceBank r w Y Z).time ≤ 32+r.len*39 := by
  have a := choose_time r w Y.owner Z.owner
  have b := choose_time r w Y.read Z.read
  have c := choose_time r w Y.under Z.under
  simp only [replaceBank,bind_time,ref_time,ref_val]
  omega

def deepen (r : Axis V) (w : Finset V) (u : V → ℤ) (l : ℤ) : Pulse (V → ℤ) :=
  tab r fun i => do
    let b ← bit w i
    let k ← read u i
    test b (fun _ => intAdd k l) (fun _ => ref k)

theorem deepen_val (r : Axis V) (x : State V K) (h : V) (l : ℤ) :
    (deepen r (covers x.toStripe h) x.depth l).val =
      fun i => if x.m i = h then x.depth i+l else x.depth i := by
  simp only [deepen,tab_val,bind_val,test_val,Pulse.read,bit,intAdd,
    ref_val,decide_eq_true_eq,mem_covers]

omit [Fintype V] in
theorem deepen_time (r : Axis V) (w : Finset V) (u : V → ℤ) (l : ℤ) :
    (deepen r w u l).time ≤ 4+r.len*17 := by
  refine tab_le r (n:=13) ?_
  intro i
  simp only [bind_time,bit,Pulse.read,test_time,intAdd,ref_time]
  split <;> decide

def record (r : Axis V) (x : State V K) (z : View V K) (e : Event V K) :
    Pulse (Entry V K) := do
  let L ← ref x.bank
  let u ← tab r (fun _ => ref L)
  let g ← ref x.m
  let w ← ref e.scope
  let y ← ref x.nodes
  let q ← ref x.q
  let b ← ref e.low
  let j ← ref b.B
  let d ← ref (Batch.Deck.mk g w y u q g j)
  let h ← ref z.origin
  let a ← ref z.frame
  let v ← ref e
  ref ⟨v,h,d,a⟩

omit [DecidableEq V] [Fintype V] in
theorem record_time (r : Axis V) (x : State V K) (z : View V K) (e : Event V K) :
    (record r x z e).time ≤ 32+r.len*5 := by
  have j := tab_le r (p:=fun _ => ref x.bank) (n:=1) (fun _ => le_rfl)
  simp only [record,bind_time,ref_time,ref_val]
  omega

end

def advance (r : Axis V) (x : State V K) (h : V) (l : ℤ) (z : View V K) :
    Pulse (State V K × Entry V K) := do
  let b ← ref z.below
  let j ← ref b.toBed
  let v ← ref b.nodes
  let f ← ref z.row
  let u ← join j v
  let w ← join f u
  let g ← join l w
  let c ← join h g
  let y ← ref x.toStripe
  let D ← pop r y c
  let y' ← fst D
  let m ← snd D
  let s ← ref m.scope
  let Y ← ref z.inner
  let Z ← ref x.bank
  let L ← replaceBank r s Y Z
  let d ← ref x.depth
  let d' ← deepen r s d l
  let t ← ref (State.mk y' L d')
  let a ← record r x z m
  join t a

theorem advance_val (r : Axis V) (x : State V K) (h : V) (l : ℤ) (z : View V K) :
    (advance r x h l z).val = (descend x h l z,write x h l z) := by
  simp only [advance,bind_val,ref_val,Pulse.join,pop_val,fst,snd,Unroll.emit,
    record,replaceBank_val,deepen_val,tab_val,descend,write]

omit [Fintype V] in
theorem advance_time (r : Axis V) (x : State V K) (h : V) (l : ℤ) (z : View V K) :
    (advance r x h l z).time ≤ 256+r.len*128 := by
  let w := (h,l,z.row,z.below.toBed,z.below.nodes)
  let e := (pop r x.toStripe w).val.2
  have p := pop_time r x.toStripe w
  have j := replaceBank_time r e.scope z.inner x.bank
  have d := deepen_time r e.scope x.depth l
  have b := record_time r x z e
  simp only [advance,bind_time,ref_val,ref_time,fst,snd,Pulse.join]
  unfold e at j d b
  unfold w at p j d b
  omega

end
end FastLDMI.Tier.Traverse
