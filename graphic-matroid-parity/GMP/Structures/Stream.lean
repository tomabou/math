import GMP.Structures.Fan

/-!
# A bounded scan into a handler

The input is read-only, the handler state is owned and the two
may have different representations. The number of input items
is a previously computed scalar. The same loop supports loading
and purging a whole collection.
-/

namespace GMP.Structures.Mutations

open GMP.Cost

variable {A B E S K : Type}

abbrev Read (E A : Type) := E × ℕ → Run A
abbrev Scan (E S : Type) := ((ℕ × Bool) × E) × S

def feed (get : Read E A) (p : Handler A S)
    (i : ℕ) (s : Scan E S) : Run (Scan E S) :=
  Cost.bind (get (s.1.2,i)) fun x =>
  frame p (s.1,s.2,s.1.1.2,x)

def stream (get : Read E A) (p : Handler A S) (s : Scan E S) : Run (E × S) :=
  let z := loop s.1.1.1 (feed get p) s
  ((z.1.1.2,z.1.2),z.2)

def collect (get : Read E A) (e : E) (n : ℕ) : Multiset A :=
  ((List.range n).map fun i => (get (e,i)).1 : List A)

variable {get : Read E A} {p : Handler A S} {e : E} {s : S} {c n u : ℕ}
  {L : Multiset A → Prop} {R : S → Multiset A → Prop}
  {x y : Multiset A} {b : Bool}

theorem stream_checked [Field K] [DecidableEq K] (a : Scalar K A)
    (hx : Expr K get) (hu : Checked K p) :
    Checked K (stream get p) := by certify_cost

theorem collect_succ (get : Read E A) (e : E) (n : ℕ) :
    collect get e (n+1) = collect get e n + {(get (e,n)).1} := by
  simp [collect,List.range_succ,← Multiset.coe_add]

theorem collect_mem {v : A} : v ∈ collect get e n ↔
    ∃ i < n, (get (e,i)).1 = v := by simp [collect]

theorem stream_spec (h : Supports p L R c)
    (time : ∀ i < n, (get (e,i)).2 ≤ u) (r : R s x)
    (lx : L x) (ly : L y) (t : Toggled b (collect get e n) x y) :
    let z := stream get p (((n,b),e),s)
    z.1.1 = e ∧ R z.1.2 y ∧ z.2 ≤ 1+n*(u+c+3) := by
  have loop_spec (d : ℕ) :
      let z := loop n (feed get p) (((d,b),e),s)
      z.1.1 = ((d,b),e) ∧ R z.1.2 y ∧ z.2 ≤ 1+n*(u+c+3) := by
    induction n generalizing y with
    | zero =>
      have eq : x = y := by
        cases b <;> simpa [Toggled,collect,eq_comm] using t
      exact ⟨rfl,eq ▸ r,by simp⟩
    | succ n ih =>
      rw [collect_succ] at t
      obtain ⟨w,left,right,lw⟩ := t.split lx ly h.smaller
      have op : Toggle (b,(get (e,n)).1) w y := by
        simpa [Toggle,Toggled] using right
      let z := loop n (feed get p) (((d,b),e),s)
      have sub := ih (fun i hi => time i (by omega)) lw left
      have cfg : z.1.1 = ((d,b),e) := sub.1
      have a : z.2 ≤ 1+n*(u+c+3) := sub.2.2
      have cur := h.change sub.2.1 lw ly op
      have ob : (p (z.1.2,b,(get (e,n)).1)).2 ≤ c := cur.2
      have eq : feed get p n z.1 =
          ((((d,b),e),(p (z.1.2,b,(get (e,n)).1)).1),
            (get (e,n)).2+(p (z.1.2,b,(get (e,n)).1)).2+1) := by
        simp only [feed,cfg,Cost.bind,frame]
      rw [loop_succ]
      dsimp only
      rw [eq]
      refine ⟨rfl,cur.1,?_⟩
      rw [Nat.succ_mul]
      have := time n (by omega)
      change z.2+((get (e,n)).2+(p (z.1.2,b,(get (e,n)).1)).2+1)+2 ≤ _
      omega
  have a := loop_spec n
  exact ⟨congrArg Prod.snd a.1,a.2⟩

end GMP.Structures.Mutations
