import Rank2.Large.Secondary

/-! Compute the two translated denominators at the point where the trial succeeded. -/
set_option autoImplicit false
set_option exponentiation.threshold 10000
noncomputable section
namespace Rank2.Large.Batch
open Matrix Finset Module Run Code Scheme Polynomial Transfer Pencil

variable {d m n p r G b h : ℕ} {I J K : Type} [Field K] [DecidableEq K]
  [Fintype I] [Online.Address I] [Fintype J] [Online.Address J] [DecidableEq I] [DecidableEq J]
  {R Z : ℕ[X]} {g : Gauge K} {z : Fin d → K} {t : Fin m → K}
  {D : Instance m I J K} {S W : Finset (Fin m)}
  {L : Matrix I (Line m) K} {u : Resources d m r G R Z} {a : Named m r}
  {v₀ : Data n p m K} {s : Support m} {P : Matrix (Fin p) (Fin n) K}
  {J' : Type} [Fintype J'] [Online.Address J'] [DecidableEq J'] {T : Instance m I J' K}
  {E : Matrix a.F I K} {x y t' : Fin m → K}
  {N w H : ℕ} {k : Scheme N w H G}
  {V : Wire} {ξ : V K}


namespace Tuning
abbrev Input (m : ℕ) (I J : Type) :=
  Both (Original m I J) (Point m)

def left (m : ℕ) (I J : Type) : Code (Input m I J) (Mat I (Line m)) := .seq .fst .fst
def pole (m : ℕ) (I J : Type) : Code (Input m I J) (Mat (Line m) (Line m)) :=
  .seq .fst (.seq .snd .fst)
def right (m : ℕ) (I J : Type) : Code (Input m I J) (Mat (Line m) J) :=
  .seq .fst (.seq .snd .snd)

def resolve (k : Scheme N w H G) (m : ℕ) (I J : Type) :=
  k.resolvent (pole m I J) (scalesOf .snd)

def prior (k : Scheme N w H G) (m : ℕ) (I J : Type) :=
  let c := pole m I J
  Scheme.plus c (k.times (k.times c (resolve k m I J)) c)

def post (k : Scheme N w H G) (m : ℕ) (I J : Type) [Fintype I] [Online.Address I] [Fintype J] [Online.Address J] :=
  let c := pole m I J
  let l := left m I J
  let r := right m I J
  let s := resolve k m I J
  let q := k.pinv (k.times (k.times l s) r)
  let l' := Scheme.plus l (k.times (k.times l s) c)
  let r' := Scheme.plus r (k.times (k.times c s) r)
  Scheme.minus (prior k m I J) (k.times (k.times r' q) l')

omit [DecidableEq I] [DecidableEq J] in
theorem compiled (k : Scheme N w H G) (hd : D.Small g b)
    (hi : Fintype.card I ≤ N) (hj : Fintype.card J ≤ N) (hm : Fintype.card (Line m) ≤ N)
    (hb : 2 ≤ b) (hx : Stage.Bounded g b x) (hr : regular D.C (scales x)) :
    ∃ e Q, Elim.Pivot (D.value x) e Q ∧
      k.Done g b (D.data,x) (prior k m I J) (advance D.C (D.movement x)) 10 ∧
      k.Done g b (D.data,x) (post k m I J) (inner D.C (D.movement x) D.L D.R Q) 43 := by
  let ξ : Input m I J K := (D.data,x)
  have hl : k.Done g b ξ (left m I J) D.L 0 := Done.start k ⟨rfl,le_rfl,le_rfl⟩ hd.1
  have hc : k.Done g b ξ (pole m I J) D.C 0 := Done.start k ⟨rfl,le_rfl,le_rfl⟩ hd.2.1
  have hr' : k.Done g b ξ (right m I J) D.R 0 := Done.start k ⟨rfl,le_rfl,le_rfl⟩ hd.2.2
  have hs : k.Done g b ξ (scalesOf .snd) (scales x) 1 :=
    scales_ok k ⟨rfl,Nat.zero_le _,le_rfl⟩ hx hb hm
  have hy : k.Done g b ξ (resolve k m I J) (D.movement x) 7 :=
    resolvent_ok hc hs hm (of_regular hr)
  obtain ⟨e,Q,hq,hQ⟩ := (((hl.mul hy hi hm hm).mul hr' hi hm hj)).pivot hi hj
  have ha := hc.add ((hc.mul hy hm hm hm).mul hc hm hm hm) hm hm
  have hl' := hl.add ((hl.mul hy hi hm hm).mul hc hi hm hm) hi hm
  have hr'' := hr'.add ((hc.mul hy hm hm hm).mul hr' hm hm hj) hm hj
  have hz := ha.sub ((hr''.mul hq hm hj hi).mul hl' hm hi hm) hm hm
  exact ⟨e,Q,hQ,ha,hz⟩

end Tuning
end Rank2.Large.Batch
