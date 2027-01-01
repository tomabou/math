import FastLDMI.Audit.Sites.Glue
import FastLDMI.Audit.Sites.Fork
import FastLDMI.Audit.Sites.Pour

/-!
Operational version of DNS split-and-survey recursion with the row lists
explicit throughout. `FreshRows` and `ChainRows` have no axis parameter.
The initial compact index is reused along the large branch, and only
the unreached portion of the small branch starts a fresh index.
-/

open Matrix Finset LDMI
namespace FastLDMI.Audit.Sites
open Arms Arms.Dag Arms.Coordinates

variable {V K : Type} [DecidableEq V] [Field K] {d : Axis V}
    {s u : Finset V} {h : V → V} {B : Matrix V V K} {f : V → K}
    {n k j m : ℕ}

open Arms.DNS
variable [DecidableEq K]

mutual
inductive FreshRows (h : V → V) (B : Matrix V V K) (k : ℕ) :
    List V → List (Label V K) → ℕ → Prop
  | empty : FreshRows h B k [] [] emptyFee
  | init {v l P m} :
      ChainRows h B k (v :: l) (partners h (v :: l)).result v (v :: l)
        (Seg.prepare B (v :: l) v k (v :: l)).result P m →
      FreshRows h B k (v :: l) P
        (startFee+(partners h (v :: l)).time+(Seg.prepare B (v :: l) v k (v :: l)).time+m)

inductive ChainRows (h : V → V) (B : Matrix V V K) (k : ℕ) :
    List V → (V → V) → V → List V → Seg V → List (Label V K) → ℕ → Prop
  | leaf {xs mate v l T} : l.length ≤ 2 →
      ChainRows h B k xs mate v l T [(writeLeaf K v l).result] (writeLeaf K v l).time
  | split {xs mate v l T} {c : Measured (Fork V K)} {P u L R j b m} :
      2 < l.length → c = cut B mate xs k v l T →
      PourRows h B c.result.left c.result.column P u j →
      FreshRows h B k u L b →
      ChainRows h B k xs mate v c.result.right c.result.root R m →
      ChainRows h B k xs mate v l T (splice P L R).result
        (recurseFee+c.time+j+b+m+(splice P L R).time)
end

theorem fresh_pad {P : List (Site V K)} (z : Fresh d h B k s P m) :
    ∃ L, FreshRows h B k (order d s) L m ∧ project L = P := by
  induction z using Fresh.rec (motive_2 := fun xs mate v s T P m _ =>
    ∃ L, ChainRows h B k xs mate v (order d s) T L m ∧ project L = P) with
  | empty =>
    rw [show order d ∅ = [] by simp [order]]
    exact ⟨_,.empty,rfl⟩
  | init e _ ih =>
    obtain ⟨L,p,w⟩ := ih
    rw [e] at p ⊢
    exact ⟨_,.init p,w⟩
  | @leaf xs mate v s T b =>
    have q := ChainRows.leaf (h:=h) (B:=B) (k:=k) (mate:=mate) (v:=v) (T:=T) (xs:=xs)
      (l:=order d s) (by simpa using b)
    rw [writeLeaf_result,writeLeaf_time,length_order] at q
    exact ⟨_,q,by simp [project,Label.site,singletonSite]⟩
  | @split xs mate v s T c P u L R j b m a w r _ _ f g =>
    obtain ⟨left,right⟩ := cut_ready (ready d s) w
    obtain ⟨P',p,rfl⟩ := pour_pad r
    obtain ⟨L',q,rfl⟩ := f
    obtain ⟨R',o,rfl⟩ := g
    rw [← left] at p
    rw [← right] at o
    rw [← (splice_exact P' L' R').2]
    exact ⟨_,.split (by simpa using a) w p q o,(splice_exact _ _ _).1⟩

end FastLDMI.Audit.Sites
