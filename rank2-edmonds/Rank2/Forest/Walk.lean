import Rank2.Forest.Agree

/-! Deterministic search by static specialization to already discovered
tree labels. Each conditional tests both actual coordinates. Its two
continuations use the addresses corresponding to their branch. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Lead
open Internal Code Run

variable {m : ℕ} {J K : Type} [Field K] [DecidableEq K] {S D : Support m} {T : Tree S}
    {a f : Left m K} {b : Right m K} {C : Mid m K} {R : Matrix (Line m) J K}
    {A B : Wire} {x : A K} {g : Gauge K} {n w h v t : ℕ}
    {p q : Bank A Unit (Line m)} {Q : B K → Prop} {k : Guide m J → Code A B}

def walk (T : Tree S) (p q : Bank A Unit (Line m)) (k : Guide m J → Code A B) :
    ℕ → Fin m → Code A B
  | 0,i => k (line (T.parent i) i)
  | n+1,i =>
    .cond (compare p q T.root (T.jump n i)) (walk T p q k n i) (walk T p q k n (T.jump n i))

def select (T : Tree S) (p q : Bank A Unit (Line m)) (n : ℕ) (G : Guide m J)
    (k : Guide m J → Code A B) : List (Fin m) → Code A B
  | [] => k G
  | i::l => .cond (compare p q T.root i) (select T p q n G k l) (walk T p q k n i)

def start (T : Tree S) (p q : Bank A Unit (Line m)) (n : ℕ) (L : Lead m J)
    (k : Guide m J → Code A B) : Code A B :=
  .cond (compare p q T.root T.root)
    (select T p q n L.accept k L.sites) (k (line T.root T.root))

theorem walk_runs (T : Tree S) (hp : Delivers g p x a w h)
    (hq : Delivers g q x f w h) (n : ℕ) (i : Fin m)
    (hk : let j := T.locate (Agrees a f T.root) n i
          Runs g (k (line (T.parent j) j)) x Q v t) :
    Runs g (walk T p q k n i) x Q (n*(10*w+17)+v) (max (4*h+7) t) := by
  induction n generalizing i with
  | zero => exact hk.weaken (by omega) (le_max_right ..)
  | succ n ih =>
    have hc : Runs g (if decide (Agrees a f T.root (T.jump n i)) then walk T p q k n i
        else walk T p q k n (T.jump n i)) x Q (n*(10*w+17)+v) (max (4*h+7) t) := by
      simp only [Tree.locate] at hk
      by_cases he : Agrees a f T.root (T.jump n i)
      · rw [ite_eq_left (decide_eq_true he)]
        exact ih i (by simpa [he] using hk)
      · rw [ite_eq_right (by simp [he])]
        exact ih _ (by simpa [he] using hk)
    rw [walk,Nat.succ_mul]
    exact (Runs.cond (f := fun z => if z then walk T p q k n i else walk T p q k n (T.jump n i))
      (compare_ok hp hq _ _) hc).weaken (by omega) (by omega)

theorem select_runs (hd : Inside S D) (hl : Live S b) (ho : T.Oriented C b)
    (hp : Delivers g p x a w h) (hq : Delivers g q x (T.predicted C b) w h)
    (hn : m ≤ 2^n) (hr : Agrees a (T.predicted C b) T.root T.root)
    {l : List (Fin m)} {G : Guide m J}
    (hi : ∀ i ∈ l, S i = true)
    (hc : (∀ i ∈ l, Agrees a (T.predicted C b) T.root i) → Double D S a C b R G)
    (hk : ∀ G, Double D S a C b R G → Runs g (k G) x Q v t) :
    Runs g (select T p q n G k l) x Q ((l.length+n)*(10*w+17)+v) (max (4*h+7) t) := by
  induction l with
  | nil => exact (hk G (hc (by simp))).weaken (Nat.le_add_left ..) (le_max_right ..)
  | cons i l ih =>
    have he : Runs g (if decide (Agrees a (T.predicted C b) T.root i)
        then select T p q n G k l else walk T p q k n i) x Q
        ((l.length+n)*(10*w+17)+v) (max (4*h+7) t) := by
      by_cases hu : Agrees a (T.predicted C b) T.root i
      · rw [ite_eq_left (decide_eq_true hu)]
        exact ih (fun j hj => hi _ (List.mem_cons_of_mem _ hj))
          (fun hh => hc (by simpa using And.intro hu hh))
      · rw [ite_eq_right (by simp [hu])]
        have hf := path_fails (R := R) hd hl ho hr (hi i (by simp)) hu hn
        exact (walk_runs T hp hq n i (hk _ hf)).weaken
          (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.le_add_left ..)) _) le_rfl
    rw [select,List.length_cons]
    exact (Runs.cond (f := fun z => if z then select T p q n G k l else walk T p q k n i)
      (compare_ok hp hq _ _) he).weaken (by ring_nf; omega) (by omega)

def work (n w : ℕ) := (4+n)*(10*w+17)

theorem start_runs {L : Lead m J} (hm : L.Valid D T a C b R)
    (hd : Inside S D) (hl : Live S b) (ho : T.Oriented C b)
    (hp : Delivers g p x a w h) (hq : Delivers g q x (T.predicted C b) w h)
    (hn : m ≤ 2^n)
    (hk : ∀ G, Double D S a C b R G → Runs g (k G) x Q v t) :
    Runs g (start T p q n L k) x Q (work n w+v) (max (4*h+7) t) := by
  have he : Runs g (if decide (Agrees a (T.predicted C b) T.root T.root)
      then select T p q n L.accept k L.sites else k (line T.root T.root)) x Q
      ((3+n)*(10*w+17)+v) (max (4*h+7) t) := by
    by_cases hr : Agrees a (T.predicted C b) T.root T.root
    · rw [ite_eq_left (decide_eq_true hr)]
      exact (select_runs hd hl ho hp hq hn hr hm.inside (hm.clear _) hk).weaken
        (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.add_le_add_right hm.length _)) _) le_rfl
    · rw [ite_eq_right (by simp [hr])]
      exact (hk _ (root_fails hd hl hr)).weaken (Nat.le_add_left ..) (le_max_right ..)
  exact (Runs.cond (f := fun z =>
    if z then select T p q n L.accept k L.sites else k (line T.root T.root))
    (compare_ok hp hq _ _) he).weaken (by unfold work; ring_nf; omega) (by omega)

end Rank2.Forest.Lead
