import Rank2.OnlineExposure.Route

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Rank2.OnlineExposure
open Online Internal Internal.Cut 
variable {m d k L c a b : ℕ} {A B : Wire}
variable {K I J : Type} {N n l i w j u : ℕ} {D : Wire}


namespace Route
variable [Fintype I] [DecidableEq I] (r : Route (Addr J) J)

def readList (p : Code A (Table I (Addr J))) (f : (I → J) → Code A B) :
    List I → (I → J) → Code A B
  | [],z => f z
  | i::l,z => r.code (p.atIdx i) (fun y => readList p f l (Function.update z i y))

theorem readList_ok [Field K] [DecidableEq K] (h : K → ℕ) (x : A K)
    (p : Code A (Table I (Addr J))) (f : (I → J) → Code A B) (l : List I)
    (z y : I → J) (hp : p.run h x = Run.step y w)
    (he : ∀ j : J, r.value (K:=K) j = j) :
    (readList r p f l z).run h x =
      costed (l.length*r.fee (w+2))
        ((f fun i => if i ∈ l then y i else z i).run h x) := by
  induction l generalizing z with
  | nil => simp [readList]
  | cons i l ih =>
    have hv : (p.atIdx i).run h x = Run.step (y i) (w+2) := by
      simp [Code.atIdx,Code.run,hp,Run.step,Run.bind]
    rw [readList,r.ok h x _ _ hv,he,ih,costed_add,List.length_cons,Nat.succ_mul,Nat.add_comm]
    congr 3
    funext j
    by_cases e : j=i
    · subst j;simp
    · simp [e]

noncomputable def vector (I : Type) [Fintype I] [DecidableEq I]
    (j : J) (he : ∀ {K : Type} (j : J), r.value (K:=K) j = j) :
    Route (Table I (Addr J)) (I → J) where
  fee w := Fintype.card I * r.fee (w+2)
  value y := y
  code p f := readList r p f Finset.univ.toList (fun _ => j)
  ok := by
    intro K _ _ A B h x p f y w hp
    rw [readList_ok r h x p f _ _ _ hp he]
    simp

end Route

end Rank2.OnlineExposure
