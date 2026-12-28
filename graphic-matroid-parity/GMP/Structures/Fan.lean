import GMP.Structures.GroupBy
import Mathlib.Data.Multiset.Bind

/-!
# Expanding a single change into an indexed family of changes

The expansion of a record is a multiset. A loop owns the target
handler state, extending or shrinking that multiset by the indexed
optional message at each iteration. Both directions are covered by
the same induction, including the case of zero messages.
-/

namespace GMP.Structures.Mutations

open GMP.Cost GMP.Structures.GroupBy

variable {A B S K : Type}

def Toggled (b : Bool) (p x y : Multiset B) :=
  if b then y = p+x else x = p+y

abbrev Scatter (A B : Type) := ℕ × A → Run (Maybe B)

def bundle (f : Scatter A B) (n : ℕ) (x : A) :=
  all n fun i => contents (f (i,x)).1

def fanStep (f : Scatter A B) (u : Handler B S)
    (i : ℕ) (s : (ℕ × Command A) × S) : Run ((ℕ × Command A) × S) :=
  Cost.bind (f (i,s.1.2.2)) fun v =>
  branch (ret v.1)
    (fun _ => frame u (s.1,s.2,s.1.2.1,v.2))
    (fun _ => ret s)

def fan (f : Scatter A B) (u : Handler B S) (s : (ℕ × Command A) × S) : Run S :=
  let v := loop s.1.1 (fanStep f u) s
  (v.1.2,v.2)

variable {f : Scatter A B} {u : Handler B S} {a c n : ℕ}
  {L : Multiset B → Prop} {R : S → Multiset B → Prop}
  {x : A} {s : S} {p y z : Multiset B} {b : Bool}

theorem fan_checked [Field K] [DecidableEq K] (sa : Scalar K A) (sb : Scalar K B)
    (hf : Checked K f) (hu : Checked K u) : Checked K (fan f u) := by certify_cost

theorem Toggled.split {q : Multiset B} (g : Toggled b (p+q) y z) (ly : L y)
    (lz : L z) (sm : ∀ {x y}, y ≤ x → L x → L y) :
    ∃ w, Toggled b p y w ∧ Toggled b q w z ∧ L w := by
  cases b
  · change y = p+q+z at g
    exact ⟨q+z,g.trans (add_assoc _ _ _),rfl,sm (by rw [g,add_assoc]; exact Multiset.le_add_left _ _) ly⟩
  · change z = p+q+y at g
    exact ⟨p+y,rfl,g.trans (add_comm p q ▸ add_assoc q p y),sm (by rw [g,add_comm p q,add_assoc]
                                                                   exact Multiset.le_add_left _ _) lz⟩

theorem Supports.optionalAdd (su : Supports u L R c) (v : Maybe B)
    (r : R s y) (ly : L y) (lz : L z) (t : Toggled b (contents v) y z) :
    let w := opt u b (s,v)
    R w.1 z ∧ w.2 ≤ c+1 := by
  cases b
  · exact su.minus r ly t
  · exact su.plus r lz t

theorem Supports.fanLoop (su : Supports u L R c) (r : R s y) (ly : L y) (lz : L z)
    (t : Toggled b (bundle f n x) y z) (time : ∀ i < n, (f (i,x)).2 ≤ a) (d : ℕ) :
    let w := loop n (fanStep f u) ((d,b,x),s)
    w.1.1 = (d,b,x) ∧ R w.1.2 z ∧ w.2 ≤ 1+n*(a+c+4) := by
  induction n generalizing z with
  | zero =>
    have e : y = z := by cases b <;> simpa [Toggled,bundle,eq_comm] using t
    exact ⟨rfl,e ▸ r,by simp⟩
  | succ n ih =>
    rw [loop_succ]
    rw [bundle,all_succ] at t
    obtain ⟨w,first,last,lw⟩ := t.split ly lz su.smaller
    let p := loop n (fanStep f u) ((d,b,x),s)
    have q := ih lw first (fun i hi => time i (by omega))
    have keep : p.1.1 = (d,b,x) := q.1
    have prev : p.2 ≤ 1+n*(a+c+4) := q.2.2
    have m := su.optionalAdd (f (n,x)).1 q.2.1 lw lz last
    have id : fanStep f u n p.1 =
        let v := opt u b (p.1.2,(f (n,x)).1)
        (((d,b,x),v.1),(f (n,x)).2+v.2+1) := by
      have pair : p.1 = ((d,b,x),p.1.2) := Prod.ext keep rfl
      by_cases e : (f (n,x)).1.1 = true
      · simp only [fanStep,Cost.bind,keep,opt,branch,ret,frame,e,ite_true]
      · simp only [fanStep,Cost.bind,keep,opt,branch,ret,frame,e]
        exact congrArg (fun t => (t,(f (n,x)).2+1+1)) pair
    dsimp only
    rw [id]
    refine ⟨rfl,m.1,?_⟩
    rw [Nat.succ_mul]
    have tm := time n (by omega)
    have step : (opt u b (p.1.2,(f (n,x)).1)).2 ≤ c+1 := m.2
    change p.2 + ((f (n,x)).2+(opt u b (p.1.2,(f (n,x)).1)).2+1)+2 ≤ _
    omega

theorem Supports.fanRun (su : Supports u L R c) (r : R s y) (ly : L y) (lz : L z)
    (t : Toggled b (bundle f n x) y z) (time : ∀ i < n, (f (i,x)).2 ≤ a) :
    let w := fan f u ((n,b,x),s)
    R w.1 z ∧ w.2 ≤ 1+n*(a+c+4) := (su.fanLoop r ly lz t time n).2

theorem Toggle.bind {a : Command A} {s t : Multiset A}
    (e : Toggle a s t) (g : A → Multiset B) :
    Toggled a.1 (g a.2) (s.bind g) (t.bind g) := by
  rcases a with ⟨b,x⟩
  cases b <;> simp only [Toggle,Toggled,Bool.false_eq_true,ite_false,ite_true] at *
  · rw [e,Multiset.cons_bind]
  · rw [e,Multiset.cons_bind]

end GMP.Structures.Mutations
