import Rank2.UniformForest.First

/-! Bridge a successful-or-empty first answer to the source choose
instruction with a charged exit branch. -/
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
variable {p : I → Code A Flag} {l : List I} {w : ℕ}

def leave (x : A K) : Option I → Outcome (fun _ : I => A) K
  | none => .fail
  | some i => .send i x

theorem picked {a : Option I} (ht : Trace h (Flow.first p l) x w b (.send a x)) :
    Trace h (Flow.choose p l) x w b (leave x a) := by
  intro D B no k u
  have he := ht D B no (fun r => r.elim (Code.seq Code.fst no) k) u
  unfold Flow.choose Forest.Branch.pick
  unfold Flow.first at he
  rw [he]
  cases a
  · simp only [leave,Outcome.follow,Option.elim,Code.run,Run.bind,Run.pure,Nat.zero_add,
      Nat.zero_max]
  · rfl

@[macro_inline] def choose (e : Marks (Flow.first p l) id c b) :
    FF (Flow.choose p l) c (b+1) where
  run h y :=
    let t := e.run h y
    ⟨t.val.map (fun i => ⟨i,y⟩),t.work+16,t.peak⟩
  ok := by
    intro K _ _ N h y x hx
    obtain ⟨w,ht,hw⟩ := e.ok h hx
    have he := picked ht
    have hv := hw.charge (show 16 ≤ 16384 by decide)
    simp only [id_eq] at he
    cases ho : (e.run h y).val with
    | none =>
      rw [ho] at he
      exact .fail (by simp [ho]) he hv
    | some i =>
      rw [ho] at he
      exact .send (z:=i) (v:=y) (by simp [ho]) he (hx.mono (Nat.le_add_right ..)) hv
  same := by
    intro K _ _ h g y
    simp only [Online.Same,(e.same h g y).1,(e.same h g y).2,and_self]

@[macro_inline] def orderedChoose [Online.Address I] [Online.Numbered I]
    [OnlineLocal.InOrder I] [Fintype I] (e : ∀ i, EC (p i) c b) (hc : b+16 ≤ c) :
    FF (Flow.choose p (Online.ordered Finset.univ)) c 2 :=
  choose (ordered e hc)

end Search
end Rank2.UniformForest
