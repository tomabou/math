import Rank2.Forest.Capture
import Rank2.Forest.Label

/-! A labelled form of the path search for reuse inside an epoch. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Lead
open Internal Code Run

variable {m : ℕ} {J K : Type} [Field K] [DecidableEq K] {S D : Support m} {T : Tree S}
    {a f : Left m K} {b : Right m K} {C : Mid m K} {R : Matrix (Line m) J K}
    {A : Wire} {x : A K} {g : Gauge K} {n w h : ℕ}
    {p q : Bank A Unit (Line m)}

def dive (T : Tree S) (p q : Bank A Unit (Line m)) :
    ℕ → Fin m → Select A (Guide m J)
  | 0,i => .label (line (T.parent i) i)
  | n+1,i =>
    .branch (compare p q T.root (T.jump n i)) (dive T p q n i) (dive T p q n (T.jump n i))

def trace (T : Tree S) (p q : Bank A Unit (Line m)) (n : ℕ) (G : Guide m J) :
    List (Fin m) → Select A (Guide m J)
  | [] => .label G
  | i::l => .branch (compare p q T.root i) (trace T p q n G l) (dive T p q n i)

def route (T : Tree S) (p q : Bank A Unit (Line m)) (n : ℕ) (L : Lead m J) :
    Select A (Guide m J) :=
  .branch (compare p q T.root T.root)
    (trace T p q n L.accept L.sites) (.label (line T.root T.root))

theorem dived (T : Tree S) (hp : Delivers g p x a w h)
    (hq : Delivers g q x f w h) (n : ℕ) (i : Fin m) {Q : Guide m J → Prop}
    (hk : let j := T.locate (Agrees a f T.root) n i
          Q (line (T.parent j) j)) :
    Selects g (dive T p q n i) x Q (n*(10*w+17)) (4*h+7) := by
  induction n generalizing i with
  | zero => exact Selects.label hk
  | succ n ih =>
    simp only [Tree.locate] at hk
    rw [dive,Nat.succ_mul]
    refine (Selects.cond (v := n*(10*w+17)) (b := 4*h+7) (compare_ok hp hq _ _) ?_ ?_).weaken
      (by omega) (by omega)
    · intro he
      exact ih i (by simpa [he] using hk)
    · intro he
      exact ih _ (by simpa [he] using hk)

theorem traced (hd : Inside S D) (hl : Live S b) (ho : T.Oriented C b)
    (hp : Delivers g p x a w h) (hq : Delivers g q x (T.predicted C b) w h)
    (hn : m ≤ 2^n) (hr : Agrees a (T.predicted C b) T.root T.root)
    {l : List (Fin m)} {G : Guide m J}
    (hi : ∀ i ∈ l, S i = true)
    (hc : (∀ i ∈ l, Agrees a (T.predicted C b) T.root i) → Double D S a C b R G) :
    Selects g (trace T p q n G l) x (Double D S a C b R)
      ((l.length+n)*(10*w+17)) (4*h+7) := by
  induction l with
  | nil => exact Selects.label (hc (by simp))
  | cons i l ih =>
    rw [trace,List.length_cons]
    refine (Selects.cond (v := (l.length+n)*(10*w+17)) (b := 4*h+7)
      (compare_ok hp hq _ _) ?_ ?_).weaken (by ring_nf; omega) (by omega)
    · intro hu
      exact ih (fun j hj => hi _ (List.mem_cons_of_mem _ hj))
        (fun hh => hc (by simpa using And.intro hu hh))
    · intro hu
      have hf := path_fails (R := R) hd hl ho hr (hi i (by simp)) hu hn
      exact (dived (Q := Double D S a C b R) T hp hq n i hf).weaken
        (Nat.mul_le_mul_right _ (Nat.le_add_left ..)) le_rfl

theorem routed {L : Lead m J} (hm : L.Valid D T a C b R)
    (hd : Inside S D) (hl : Live S b) (ho : T.Oriented C b)
    (hp : Delivers g p x a w h) (hq : Delivers g q x (T.predicted C b) w h)
    (hn : m ≤ 2^n) :
    Selects g (route T p q n L) x (Double D S a C b R) (work n w) (4*h+7) := by
  refine (Selects.cond (v := (3+n)*(10*w+17)) (b := 4*h+7)
      (compare_ok hp hq _ _) ?_ ?_).weaken (by unfold work; ring_nf; omega) (by omega)
  · intro hr
    exact (traced hd hl ho hp hq hn hr hm.inside (hm.clear _)).weaken
      (Nat.mul_le_mul_right _ (Nat.add_le_add_right hm.length _)) le_rfl
  · intro hr
    exact Selects.label (root_fails hd hl hr)

end Rank2.Forest.Lead
