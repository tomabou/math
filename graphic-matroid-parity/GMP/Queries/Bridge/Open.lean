import GMP.Queries.Bridge.Seek

/-!
# From empty storage to an open interval

Allocate the arrays once. At an opening, stream the newly named
edges into the already empty graph. Only the local pool receives
the initial changes to representatives. No temporary representative
is sent to a deeper level.
-/

namespace GMP.Queries.Bridge

open GMP.Cost GMP.Structures GMP.Structures.Mutations Keys.Index Net
open Keys (Bit)

abbrev Ready (d : ℕ) (A B : Type) := Data d A B (Pool.Data A)
abbrev Sizes := ℕ × ℕ × ℕ × ℕ

variable {A B E Y : Type} {d c k u m : ℕ} {C : Config}
  {v V : Multiset (Edge A B)} {b x : Multiset (Row A)}
  {t : Test d A B Y} {rate : ℕ → ℕ} {s : Ready d A B}
  {e : E} {get : Read E (Edge A B)}

def Config.sizes (C : Config) : Sizes := (C.M,C.F,C.N,C.h)

def times (d : ℕ) (m : ℕ) : Run ℕ :=
  Cost.mul m (Marks.capacity 1 d)

def room (d : ℕ) (m : ℕ) : Run ℕ :=
  Cost.bind (times d m) fun i =>
  Cost.bind (Cost.mul 2 i) fun a =>
  Cost.bind (Cost.mul 2 m) fun b =>
  Cost.add a b

def prepare (d : ℕ) (t : Test d A B Y) (z : A × B) (x : Sizes) : Run (Ready d A B) :=
  Cost.bind (room d x.1) fun m =>
  Cost.bind (Pool.init (0,0,z) x.1) fun a =>
  Cost.bind (Pool.init z.1 m) fun p =>
  let r := frame (Net.init d t z) ((a,p),((x.1,x.2.1,1),x.2.2.1),x.2.2.2)
  ((r.1.1.1,r.1.2,r.1.1.2),r.2)

def Empty (C : Config) (d : ℕ) (t : Test d A B Y) (s : Ready d A B) :=
  Held C d t (free (Pool.Valid (C.capacity d))) 0 s 0 0

theorem room_spec (C : Config) (d : ℕ) : (room d C.M).1 = C.capacity d := by
  have e : C.M * Marks.capacity 1 d = Marks.capacity C.M d := by
    induction d with
    | zero => simp [Marks.capacity]
    | succ d ih =>
      rw [Marks.capacity,Marks.capacity,Nat.mul_add,Nat.mul_left_comm C.M 4,ih]
      rw [Nat.mul_left_comm C.M 2,Nat.mul_one]
  change 2*(C.M*Marks.capacity 1 d)+_ = _
  exact e ▸ rfl

theorem prepare_checked (a : Scalar Bit A) (e : Scalar Bit B) (w : Works (viewTest t) rate)
    (z : A × B) : Checked Bit (prepare d t z) := by
  have rc : Checked Bit (room d) := by certify_cost
  change Checked Bit (prepare d t z)
  certify_cost [Pool.init_checked a z.1,
    Pool.init_checked (.pair .index (.pair .index (.pair a e))) (0,0,z),init_checked (.pair a e) w z]

def prepCost (C : Config) (d r : ℕ) :=
  (C.M+1)*(r+3)+d*(22+17*C.M+11*(C.N*C.F))+26+14*C.M+14*C.capacity d

theorem prepare_spec (w : Works (viewTest t) rate) (z : A × B) (C : Config) :
    let r := prepare d t z C.sizes
    Empty C d t r.1 ∧ r.2 ≤ prepCost C d (rate C.h) := by
  have q := Pool.init_spec C.M (0,0,z)
  have r := Pool.init_spec (C.capacity d) z.1
  have i := Net.init_spec w z C.M C.F C.N C.h 0
  simp only [prepare,Config.sizes,Cost.bind,frame,room_spec,q.2,r.2]
  refine ⟨⟨q.1,Marks.coupled_empty ?_ w z _ _ _ _⟩,?_⟩
  · simp [free,output,r.1]
  · have tm : (room d C.M).2 = 7 := rfl
    simp only [pow_zero] at i
    unfold prepCost
    omega

def stock (d : ℕ) (t : Test d A B Y) (z : A × B) (get : Read E (Edge A B))
    (w : (ℕ × E) × Ready d A B) :=
  stream get (store d t z Pool.change) (((w.1.1,true),w.1.2),w.2)

theorem stock_checked (a : Scalar Bit A) (e : Scalar Bit B) (w : Works (viewTest t) rate)
    (z : A × B) (k : Expr Bit get) : Checked Bit (stock d t z get) := by
  certify_cost [stream_checked (Digit.Dynamic.row_scalar (.pair a e)) k
    (store_checked a e w z (Pool.change_checked a))]

theorem direct {S X : Type} {p : Handler X S} {R : S → Multiset X → Prop}
    {L : Multiset X → Prop} (h : Funded p L (free R) c) : Supports p L R c := by
  refine ⟨h.smaller,?_⟩
  intro s x y a r l e t
  obtain ⟨i,g,tm⟩ := h.change (k := 0) r l e t
  exact ⟨g,by omega⟩

def initialWork (d r c : ℕ) := c+(Marks.cost d r (21+2)+22)+3

theorem stock_spec (w : Works (viewTest t) rate) (pos : 0 < C.F) (z : A × B)
    (a : Empty C d t s) (g : C.Good V) (group : collect get e m = V)
    (tim : ∀ i < m, (get (e,i)).2 ≤ c) (u : ℕ) :
    let r := stock d t z get ((m,e),s)
    r.1.1 = e ∧ Live C d t V u (free (Pool.Valid (C.capacity d))) r.1.2 (input V 0) 0 ∧
    r.2 ≤ 1+m*initialWork d (rate C.h) c := by
  have act := store_spec w pos z (Pool.change_spec (C.capacity d)).funded
    (Pool.empty (A := A) C.M)
  have op : Toggled true (collect get e m) 0 V := by simp [Toggled,group]
  have actual := direct (R := fun s v => Held C d t
    (free (Pool.Valid (C.capacity d))) 0 s v 0) act
  have l := stream_spec actual tim a C.good_empty g op
  exact ⟨l.1,⟨_,_,0,le_rfl,rfl,l.2.1,by simp⟩,l.2.2⟩

end GMP.Queries.Bridge
