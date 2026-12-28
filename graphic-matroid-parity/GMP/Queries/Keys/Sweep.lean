import GMP.Queries.Keys.Point

/-!
# Search in a dynamic comparison index

We keep the last successful address, leaving it unchanged on a
failed tag. A complete pass costs polynomial time in the common
coordinate width, independent of the number of stored rows.
-/

namespace GMP.Queries.Keys.Index

open GMP.Cost GMP.Structures GMP.Structures.Mutations
open GMP.Queries.Keys.Buckets (Answers)

variable {X Y : Type} {T : Test X Y} {M h n : ℕ} {rate : ℕ → ℕ}
  {s : State} {rows : Multiset (Row X)}

abbrev Header (Y : Type) := (ℕ × ℕ × ℕ) × Y
abbrev Work (Y : Type) := (Header Y × Maybe ℕ) × Buckets.Data

def collect (z : (Header Y × Maybe ℕ) × Answer) : Run (Work Y) :=
  branch (ret z.2.2.1)
    (fun _ => ret ((z.1.1,z.2.2),z.2.1))
    (fun _ => ret (z.1,z.2.1))

def scan (T : Test X Y) (i : ℕ) (z : Work Y) : Run (Work Y) :=
  Cost.bind (frame (atTag T)
    (z.1,((z.1.1.1.1,z.1.1.1.2.1,z.1.1.1.2.2,i),z.1.1.2),z.2)) collect

def sweep (T : Test X Y) (z : Work Y) : Run (Work Y) :=
  loop z.1.1.1.1 (scan T) z

def query (T : Test X Y) (z : State × Y) : Run (State × Maybe ℕ) :=
  let a := sweep T ((((z.1.1,z.1.2.1),z.2),false,0),z.1.2.2)
  (((a.1.1.1.1.1,a.1.1.1.1.2,a.1.2),a.1.1.2),a.2)

theorem sweep_checked (v : Fast T rate) (b : Scalar Bit Y) :
    Checked Bit (sweep T) := by
  certify_cost [atTag_checked v b]

theorem query_checked (v : Fast T rate) (b : Scalar Bit Y) :
    Checked Bit (query T) := by
  certify_cost [sweep_checked v b]

def eligible (T : Test X Y) (h : ℕ) (s : Multiset (Row X)) (y : Y) (n a : ℕ) :=
  ∃ i < n, found T h s y i a

def rateQuery (k : Format) (rate : ℕ → ℕ) (h : ℕ) :=
  1+rate h*(rate h+Buckets.price k h+10)

theorem query_poly (v : Poly rate) (k : Format) : Poly (rateQuery k rate) :=
  (Poly.const 1).add (v.mul ((v.add (price_poly k)).add (.const 10)))

theorem combine {f g : ℕ → Prop} {u v : Maybe ℕ} (a : Answers f u) (b : Answers g v) :
    Answers (fun i => f i ∨ g i) (if v.1 then v else u) := by
  split
  · next h => exact ⟨fun _ => .inr (b.1 h),fun _ => h⟩
  · next h =>
    refine ⟨fun e => .inl (a.1 e),?_⟩
    rintro ⟨i,e|e⟩
    · exact a.2 ⟨i,e⟩
    · exact False.elim (h (b.2 ⟨i,e⟩))

theorem Stored.sweep (a : Stored T M h s rows) (v : Fast T rate) (legal : Legal M rows)
    (y : Y) (hn : n ≤ tags T h) :
    let d : Header Y := ((tags T h,M*tags T h,h),y)
    let z := loop n (scan T) ((d,false,0),s.2.2)
    z.1.1.1 = d ∧ z.1.2 = s.2.2 ∧ Answers (eligible T h rows y n) z.1.1.2 ∧
    z.2 ≤ 1+n*(rate h+Buckets.price T.kind h+10) := by
  let d : Header Y := ((tags T h,M*tags T h,h),y)
  induction n with
  | zero => exact ⟨rfl,rfl,by simp [loop_zero,Answers,eligible],by simp⟩
  | succ n ih =>
    dsimp only
    rw [loop_succ]
    let p := loop n (scan T) ((d,false,0),s.2.2)
    obtain ⟨p₁,p₂,c,u⟩ := ih (by omega)
    change p.1.1.1 = d at p₁
    change p.1.2 = s.2.2 at p₂
    let q := Index.atTag T (((tags T h,M*tags T h,h,n),y),s.2.2)
    obtain ⟨q₁,z,t⟩ := a.atTag v legal hn y
    change q.1.1 = s.2.2 at q₁
    have pe : p.1 = ((d,p.1.1.2),s.2.2) := Prod.ext (Prod.ext p₁ rfl) p₂
    have eq : scan T n p.1 =
        (((d,if q.1.2.1 then q.1.2 else p.1.1.2),s.2.2),q.2+1+1) := by
      have test (t : Maybe ℕ) : scan T n ((d,t),s.2.2) =
          (((d,if q.1.2.1 then q.1.2 else t),s.2.2),q.2+1+1) := by
        change ((collect ((d,t),q.1)).1,q.2+(collect ((d,t),q.1)).2+1) = _
        by_cases w : q.1.2.1 = true <;> simp [collect,branch,ret,w,q₁]
      exact (congrArg (scan T n) pe).trans (test _)
    dsimp only
    rw [eq]
    refine ⟨rfl,rfl,(combine c z).equiv ?_,?_⟩
    · intro j
      simp only [eligible]
      constructor
      · rintro (⟨i,hi,e⟩|e)
        · exact ⟨i,by omega,e⟩
        · exact ⟨n,by omega,e⟩
      · rintro ⟨i,hi,e⟩
        by_cases r : i = n
        · exact .inr (r ▸ e)
        exact .inl ⟨i,by omega,e⟩
    · change p.2 ≤ _ at u
      change q.2 ≤ _ at t
      change p.2 + (q.2+1+1)+2 ≤ _
      rw [Nat.succ_mul]
      omega

def Answered (T : Test X Y) (h : ℕ) (s : Multiset (Row X)) (y : Y) :=
  Answers (fun a => ∃ x, (a,x) ∈ s ∧ T.Hit h x y)

theorem Stored.query (a : Stored T M h s rows) (v : Fast T rate) (legal : Legal M rows)
    (y : Y) :
    let z := Index.query T (s,y)
    z.1.1 = s ∧ Answered T h rows y z.1.2 ∧ z.2 ≤ rateQuery T.kind rate h := by
  obtain ⟨n,⟨b,d⟩,w⟩ := s
  have e : n = tags T h := a.1
  have e' : (b,d) = (M*tags T h,h) := a.2.1
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e'
  subst n
  obtain ⟨p,q,r,c⟩ := a.sweep v legal y le_rfl
  refine ⟨Prod.ext (congrArg (fun z : Header Y => z.1.1) p)
    (Prod.ext (congrArg (fun z : Header Y => z.1.2) p) q),r.equiv ?_,
    c.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (v.number d).1) _)⟩
  intro j
  constructor
  · rintro ⟨i,hi,⟨u,x⟩,hx,eq,t⟩
    change u = j at eq
    subst u
    exact ⟨x,hx,i,hi,t⟩
  · rintro ⟨x,hx,i,hi,t⟩
    exact ⟨i,hi,(j,x),hx,rfl,t⟩

end GMP.Queries.Keys.Index
