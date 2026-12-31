import Rank2.UniformForest.Marks
import Rank2.OnlineLocal.Serial

/-! Generic finite search. Mixed-radix enumeration produces only
the visited prefix. A failed first search becomes the exit branch
of a choose search and does not manufacture a candidate. -/
set_option autoImplicit false
namespace Rank2.UniformForest
open UniformDense (Post Same tick pass fill fillW fill_ok filling put fill_same)
variable {α β : Type} {n m p q k t w b u : ℕ}

open Online Forest
variable {K : Type} [Field K] [DecidableEq K] {h : K → ℕ} {N c : ℕ}
    {A : Wire} {x : A K} {y : Storage A K}
    {I J : Type} {view : α → I} {i : I} {f : Select A I}
    {v : Run α}

namespace Search

variable {p : I → Code A Flag} {l : List I} {a : Option I}

theorem result (h : K → ℕ) (x : A K) (p : I → Code A Flag) (l : List I) :
    (((Large.Flow.seek p l).compile (fun _ => Code.snd (A:=UnitW))).run h ((),x)).val = x := by
  induction l with
  | nil => rw [Large.Flow.seek]; rfl
  | cons i l ih =>
    rw [Large.Flow.seek]
    change (Code.run _ (Code.cond _ _ _) _).val = _
    rw [Code.run,Run.bind_val]
    cases (Code.run h (.seq (.snd (A:=UnitW)) (p i)) ((),x)).val
    · exact ih
    rfl

theorem compiled {B D : Wire} (p : I → Code A Flag) (l : List I)
    (k : Option I → Code (Both D A) B) :
    (Large.Flow.seek p l).compile k = Forest.Branch.first (fun i => .seq .snd (p i)) k l := by
  induction l with
  | nil => rw [Large.Flow.seek,Forest.Branch.first];rfl
  | cons i l ih =>
    rw [Large.Flow.seek,Forest.Branch.first]
    exact congrArg (Code.cond _ _) ih

theorem traced {z : A K} {r : ℕ}
    (ht : Online.Trace (Large.Flow.seek p l) h x z a w r) :
    Trace h (Flow.first p l) x w r (.send a x) := by
  have he := congrArg Run.val (ht (W:=UnitW) () (fun _ => Code.snd))
  rw [result] at he
  change x=z at he
  subst z
  intro D B no k u
  rw [Flow.first,← compiled]
  exact ht u k

@[macro_inline] def first (e : EF (Large.Flow.seek p l) c b) :
    Marks (Flow.first p l) id c b where
  run h y :=
    let t := e.run h y
    ⟨t.val.1,t.work,t.peak⟩
  ok := by
    intro K _ _ N h x y hx
    obtain ⟨z,w,ht,_,hp⟩ := e.ok h hx
    exact ⟨_,traced ht,hp⟩
  same h g y := ⟨congrArg Prod.fst (e.same h g y).1,(e.same h g y).2⟩

@[macro_inline] def ordered [Online.Address I] [Online.Numbered I] [OnlineLocal.InOrder I]
    [Fintype I] (e : ∀ i, EC (p i) c b) (hc : b+16 ≤ c) :
    Marks (Flow.first p (Online.ordered Finset.univ)) id c 1 :=
  first (OnlineLocal.seek e hc)

end Search
end Rank2.UniformForest
