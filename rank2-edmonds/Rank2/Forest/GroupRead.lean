import Rank2.Forest.GroupScatter

/-! Reading the selected labels into control costs a binary search for
each component. Their directory numbers are bounded by the site count. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Code Run
open scoped Classical

namespace GroupWrite
open Bfs.Device (recoverNat recoverNat_ok)

variable {I J K : Type} {A : Wire} [Fintype I] [Fintype J] [DecidableEq J]
    [Field K] [DecidableEq K] {g : Gauge K} {x : A K} {m : ℕ}
    {owner : I → J} {ok : I → Prop} [DecidablePred ok]
    {r : I → Code A (Addr J)} {q : I → Code A Flag}

def lookup (m : ℕ) (j : J) : Select (Both A (Directory J)) (Option I) :=
  (recoverNat (width m) (Code.snd.atIdx j)).bind fun z => .label (decode z)

def reveal (m : ℕ) : Flow (Both A (Directory J)) (fun _ : J → Option I => A) :=
  (Flow.collect (lookup m)).bind fun y => .send y .fst

def select (m : ℕ) (r : I → Code A (Addr J)) (q : I → Code A Flag) :
    Select A (J → Option I) :=
  .keep (applyAll r q Finset.univ.toList) (reveal m)

omit [DecidableEq J] in
theorem lookup_ok (g : Gauge K) (x : A K) (hi : Fintype.card I ≤ m)
    (v : J → Option I) (j : J) :
    Selects g (lookup m j) (x,codes v) (fun y => y = v j) (levels m*5) 0 := by
  have hp : Meets (((Code.snd (A:=A) (B:=Directory J)).atIdx j).run
      (height g) (x,codes v)) (encode (v j)) 2 0 := ⟨rfl,le_rfl,le_rfl⟩
  refine (recoverNat_ok hp (fits hi _)).map ?_
  rintro _ rfl
  exact inverse _

omit [DecidableEq J] in
theorem reveal_ok (g : Gauge K) (x : A K) (hi : Fintype.card I ≤ m) (v : J → Option I) :
    Arrives g (reveal m) (x,codes v) (fun t a => t = v ∧ a = x)
      (Fintype.card J*(levels m*5)) 0 := by
  have h := Selects.collect (F:=lookup m) (U:=fun j y => y = v j)
    (v:=fun _ => levels m*5) (lookup_ok g x hi v)
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul] at h
  refine Arrives.bind (v:=0) (b:=0) h ?_
  rintro t _ ⟨ht,rfl⟩
  exact Arrives.send ⟨rfl,le_rfl,le_rfl⟩ ⟨funext ht,rfl⟩

def along (l : List I) (m : ℕ) (r : I → Code A (Addr J)) (q : I → Code A Flag) :
    Select A (J → Option I) :=
  .keep (applyAll r q l) (reveal m)

theorem selectedAlong (l : List I) (hl : l.length = Fintype.card I) (he : ∀ i, i ∈ l)
    (hi : Fintype.card I ≤ m) (hj : Fintype.card J ≤ m)
    (hr : ∀ i, Meets ((r i).run (height g) x) (owner i) 12 0)
    (hq : ∀ i, Meets ((q i).run (height g) x) (decide (ok i)) 24 0) :
    Selects g (along l m r q) x
      (fun f => ∀ j, Found owner ok j (f j)) (47*m*levels m) 0 := by
  have h := applied hr hq l
  rw [hl] at h
  refine ((Arrives.keep h (reveal_ok g x hi _)).change ?_).weaken ?_ le_rfl
  · rintro _ _ ⟨rfl,rfl⟩
    refine ⟨fun j => ?_,rfl⟩
    simpa [he] using found owner ok l j
  have hu : m ≤ m*levels m := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have ht := Nat.mul_le_mul_right (levels m) hj
  ring_nf at hu ht ⊢
  omega

theorem selected (hi : Fintype.card I ≤ m) (hj : Fintype.card J ≤ m)
    (hr : ∀ i, Meets ((r i).run (height g) x) (owner i) 12 0)
    (hq : ∀ i, Meets ((q i).run (height g) x) (decide (ok i)) 24 0) :
    Selects g (select m r q) x
      (fun f => ∀ j, Found owner ok j (f j)) (47*m*levels m) 0 :=
  selectedAlong Finset.univ.toList (by simp) (by simp) hi hj hr hq

end GroupWrite
end Rank2.Forest
