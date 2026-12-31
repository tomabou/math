import Rank2.Online.Descend
import Rank2.Online.Tab

/-! Lower bounds on the source cost. These are used only to account for
explicit preparation work, such as sorting the list of keys for a sweep. -/
set_option autoImplicit false
namespace Rank2.Online
open Large
variable {I α β : Type} {A B C : Wire} {m n : ℕ}

def AtLeast (p : Code A B) (n : ℕ) : Prop :=
  ∀ {K : Type} [Field K] [DecidableEq K] (h : K → ℕ) (x : A K), n ≤ (p.run h x).work

def Toll (p : Flow A B α) (n : ℕ) : Prop :=
  ∀ {K : Type} [Field K] [DecidableEq K] (h : K → ℕ) (x : A K)
    ⦃D W : Wire⦄ (e : W K) (k : α → Code (Both W B) D) {t : ℕ},
    (∀ a y, t ≤ ((k a).run h (e,y)).work) → n+t ≤ ((p.compile k).run h (e,x)).work

namespace AtLeast
variable {p : Code A B} {q : Code B C}

theorem weaken (hp : AtLeast p m) (hn : n ≤ m) : AtLeast p n :=
  fun h x => hn.trans (hp h x)

theorem none (p : Code A B) : AtLeast p 0 := fun _ _ => Nat.zero_le _

theorem seq (hp : AtLeast p m) (hq : AtLeast q n) : AtLeast (.seq p q) (m+n) :=
  fun h x => Nat.add_le_add (hp h x) (hq h _)

theorem keep {r : Code (Both A B) C} (hp : AtLeast p m) (hq : AtLeast r n) :
    AtLeast (.keep p r) (m+n) :=
  fun h x => Nat.add_le_add (hp h x) (hq h _)

theorem pair {r : Code A C} (hp : AtLeast p m) (hq : AtLeast r n) :
    AtLeast (.pair p r) (m+n) :=
  fun h x => Nat.add_le_add (hp h x) (hq h _)

theorem cond {s : Code A Flag} {p q : Code A B} (hp : AtLeast p m) (hq : AtLeast q m)
    (hs : AtLeast s n) : AtLeast (.cond s p q) (n+(1+m)) := by
  intro K _ _ h x
  simp only [Code.run,Run.bind_work,Run.step]
  refine Nat.add_le_add (hs h x) (Nat.add_le_add_left ?_ _)
  split
  · exact hp h x
  exact hq h x

theorem tab [Fintype I] (p : I → Code A B) : AtLeast (.tab p) (Fintype.card I) :=
  fun h x => card_mass (fun i => ((p i).run h x).work)

end AtLeast

namespace Toll
variable {p q : Flow A B α} {f : α → Flow B C β}

theorem weaken (hp : Toll p m) (hn : n ≤ m) : Toll p n :=
  fun h x _ _ e k _ hk => (Nat.add_le_add_right hn _).trans (hp h x e k hk)

theorem ret (i : α) : Toll (Flow.ret (A:=A) i) 0 := by
  intro K _ _ h x D W e k t hk
  rw [Nat.zero_add]
  exact hk i x

theorem exec {r : Code A B} (a : α) (hr : AtLeast r m) : Toll (Flow.exec r a) m := by
  intro K _ _ h x D W e k t hk
  rw [Trace.exec r a h x e k]
  exact Nat.add_le_add (hr h x) (hk a _)

theorem note {r : Code A B} (a : α) (hr : AtLeast r m) : Toll (Flow.note r a) m := by
  intro K _ _ h x D W e k t hk
  rw [Trace.note r a h x e k]
  exact Nat.add_le_add (hr h x) (hk a _)

theorem bind (hp : Toll p m) (hf : ∀ i, Toll (f i) n) : Toll (p.bind f) (m+n) := by
  intro K _ _ h x D W e k t hk
  rw [Nat.add_assoc]
  exact hp h x e (fun i => (f i).compile k) (fun i y => hf i h y e k hk)

theorem test {r : Code A Flag} (hp : Toll p m) (hq : Toll q m) (hr : AtLeast r n) :
    Toll (Flow.test r p q) (n+1+m) := by
  intro K _ _ h x D W e k t hk
  simp only [Flow.test,Code.run,Run.bind,Run.pure,Run.step,Nat.zero_add,Nat.add_assoc]
  refine Nat.add_le_add (hr h x) (Nat.add_le_add_left ?_ _)
  split
  · exact hp h x e k hk
  exact hq h x e k hk

theorem finish (hp : Toll p n) : AtLeast p.finish n := by
  intro K _ _ h x
  have ht := hp h x x (fun _ => (Code.snd : Code (Both A B) B)) (t:=0)
    (fun _ _ => Nat.zero_le _)
  simpa only [Flow.finish,Code.run,Run.bind,Run.pure,Nat.zero_add,Nat.add_zero] using ht

theorem trace {K : Type} [Field K] [DecidableEq K] {h : K → ℕ} {x : A K}
    {y : B K} {i : α} {w t : ℕ} (hp : Toll p n) (ht : Trace p h x y i w t) : n ≤ w := by
  have hu := hp.finish h x
  rw [ht.finish] at hu
  exact hu

end Toll
end Rank2.Online
