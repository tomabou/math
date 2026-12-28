import GMP.Time.Search.HubStep

/-!
# Inductive certificates for a filtered wave
-/

namespace GMP.Search.Hub

open GMP.Cost GMP.Queries.Digit Street Pouch

variable {A : Type} {n i j k t : ℕ} {x : A} {s : Sheet A} {m : Sparse}
  {D D' : System} {L : Links} {a : Edges} {l : List Pair}

variable {B : Sheet ℕ} {g : ℕ → Bool} {v : Array ℕ} {F : Type} {e : F}

variable {guard : Guard F} {c p r : ℕ} {m' : Sparse} {a' : Edges} {v' : Array ℕ}

variable {u : Sparse} {q : Edges} {z : Array ℕ} {p₀ : Pair}

def Delta (m u : Sparse) (j : ℕ) := m.value j = 0 ∧ u.value j ≠ 0

inductive Generated (B : Sheet ℕ) (g : ℕ → Bool) (a : Edges) : ℕ → Prop where
  | seed (p : Pair) : p ∈ a → g p.2 = true → Generated B g a p.2
  | next {i j : ℕ} : Generated B g a i → j ∈ B.rows i → g j = true → Generated B g a j

def Fits (a : Edges) (n : ℕ) := ∀ p ∈ a, p.2 < n
def BoundedRows (B : Sheet ℕ) (n : ℕ) := ∀ i j, j ∈ B.rows i → j < n

structure Trace (n : ℕ) (B : Sheet ℕ) (g : ℕ → Bool) (t : ℕ) (m : Sparse) (a : Edges)
    (i : ℕ) (u : Sparse) (q : Edges) (z : Array ℕ) : Prop where
  size : u.size = n
  fits : Fits q n
  done : i ≤ q.size
  bound : z.size ≤ i
  account : q.size + credit n B u = a.size + credit n B m
  marks : ∀ j, u.value j = m.value j ∨
    Delta m u j ∧ j < n ∧ u.value j = t ∧ Generated B g a j
  tasks : ∀ p, p ∈ q ↔ p ∈ a ∨ Delta m u p.1 ∧ p.2 ∈ B.rows p.1
  fresh : ∀ j, j ∈ z ↔ Delta m u j
  closed : ∀ j < i, ∀ p, q[j]? = some p → g p.2 = true → u.value p.2 ≠ 0

theorem begin_trace (h : m.size = n) (b : Fits a n) (B : Sheet ℕ) (g : ℕ → Bool) (t : ℕ) :
    Trace n B g t m a 0 m a #[] where
  size := h
  fits := b
  done := Nat.zero_le _
  bound := Nat.zero_le _
  account := rfl
  marks := fun _ => Or.inl rfl
  tasks := by simp [Delta]
  fresh := by simp [Delta]
  closed := fun _ k => (Nat.not_lt_zero _ k).elim

theorem Trace.old (h : Trace n B g t m a i u q z) (e : u.value j = 0) : m.value j = 0 := by
  rcases h.marks j with f | p
  · exact f.symm.trans e
  · exact (p.1.2 e).elim

theorem Trace.label (h : Trace n B g t m a i u q z) (d : Delta m u j) :
    j < n ∧ u.value j = t ∧ Generated B g a j := by
  rcases h.marks j with f | p
  · exact (d.2 (f.trans d.1)).elim
  · exact p.2

theorem Trace.generated (h : Trace n B g t m a i u q z)
    (p : p₀ ∈ q) (v : g p₀.2 = true) : Generated B g a p₀.2 := by
  rcases (h.tasks _).mp p with w | ⟨d,f⟩
  · exact .seed _ w v
  · exact .next (h.label d).2.2 f v

theorem delta_at (h : j < u.size) (e : m.value j = 0) (v : 0 < t) (k : ℕ) :
    Delta m (update u j t) k ↔ k = j ∨ Delta m u k := by
  by_cases d : k = j
  · subst k
    simp [Delta,update_at h,e,v.ne']
  simp [Delta,update_other h _ (Ne.symm d),d]

end GMP.Search.Hub

/-!
# One valid queue advance
-/

namespace GMP.Search.Hub

open GMP.Cost GMP.Queries.Digit Street Pouch

variable {A : Type} {n i j k t : ℕ} {x : A} {s : Sheet A} {m : Sparse}
  {D D' : System} {L : Links} {a : Edges} {l : List Pair}

variable {B : Sheet ℕ} {g : ℕ → Bool} {v : Array ℕ} {F : Type} {e : F}

variable {guard : Guard F} {c p r : ℕ} {m' : Sparse} {a' : Edges} {v' : Array ℕ}

variable {u : Sparse} {q : Edges} {z : Array ℕ} {p₀ : Pair}

theorem Trace.advance (h : Trace n B g t m a i u q z)
    (b : BoundedRows B n) (v : 0 < t) (p : q[i]? = some p₀)
    (w : Step B g t p₀.2 u q z m' a' v') :
    Trace n B g t m a (i+1) m' a' v' := by
  have mem : p₀ ∈ q := Array.mem_iff_getElem?.mpr ⟨i,p⟩
  have ix := (Array.getElem?_eq_some_iff.mp p).choose
  cases w with
  | skip w =>
    refine { h with done := ix, bound := h.bound.trans (Nat.le_succ _), closed := ?_ }
    intro j r p₁ q₁ e
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ r) with a | r
    · exact h.closed j a p₁ q₁ e
    subst j
    obtain rfl := Option.some.inj (q₁.symm.trans p)
    exact w e
  | set d f =>
    have e := h.old d
    have j := h.fits _ mem
    have y : p₀.2 < u.size := h.size ▸ j
    have o := delta_at y e v
    refine ⟨(update_size ..).trans h.size,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · intro x w
      simp only [Array.mem_append,List.mem_toArray,jobs_mem] at w
      exact w.elim (h.fits _) (fun a => b _ _ a.2)
    · simp only [Array.size_append]
      omega
    · rw [Array.size_push]
      exact Nat.succ_le_succ h.bound
    · have k := credit_paid j h.size d v B
      have u₁ := h.account
      simp only [Array.size_append,List.size_toArray,jobs_length]
      omega
    · intro k
      by_cases r : k = p₀.2
      · subst k
        exact .inr ⟨(o _).mpr (.inl rfl),j,update_at y t,h.generated mem f⟩
      rcases h.marks k with l | ⟨w,x,s,g⟩
      · exact .inl ((update_other y t (Ne.symm r)).trans l)
      exact .inr ⟨(o _).mpr (.inr w),x,(update_other y t (Ne.symm r)).trans s,g⟩
    · intro x
      simp only [Array.mem_append,List.mem_toArray,jobs_mem,h.tasks,o]
      by_cases r : x.1 = p₀.2
      · simp only [r,or_and_right,or_assoc]
        exact or_congr Iff.rfl or_comm
      simp only [r,false_or,false_and,or_false]
    · intro k
      rw [Array.mem_push,h.fresh,o,or_comm]
    · intro k r x l s
      rw [Array.getElem?_append_left (by omega : k < q.size)] at l
      by_cases e : x.2 = p₀.2
      · rw [e,update_at y]
        exact v.ne'
      rw [update_other y _ (Ne.symm e)]
      apply h.closed k _ x l s
      by_contra! bad
      obtain rfl : k = i := by omega
      exact e (congrArg Prod.snd (Option.some.inj (l.symm.trans p)))

abbrev Wave (n : ℕ) (B : Sheet ℕ) (g : ℕ → Bool) (t : ℕ) (m : Sparse) (a : Edges)
    (u : Sparse) (q : Edges) (z : Array ℕ) := Trace n B g t m a q.size u q z

theorem Wave.hit (w : Wave n B g t m a u q z) (e : p₀ ∈ q)
    (f : g p₀.2 = true) : u.value p₀.2 ≠ 0 := by
  obtain ⟨i,h⟩ := Array.mem_iff_getElem?.mp e
  exact w.closed _ (Array.getElem?_eq_some_iff.mp h).choose _ h f

end GMP.Search.Hub

/-!
# Complete filtered propagation with no unpaid queue scans
-/

namespace GMP.Search.Hub

open GMP.Cost GMP.Queries.Digit Street Pouch

variable {A : Type} {n i j k t : ℕ} {x : A} {s : Sheet A} {m : Sparse}
  {D D' : System} {L : Links} {a : Edges} {l : List Pair}

variable {B : Sheet ℕ} {g : ℕ → Bool} {v : Array ℕ} {F : Type} {e : F}

variable {guard : Guard F} {c p r : ℕ} {m' : Sparse} {a' : Edges} {v' : Array ℕ}

variable {u : Sparse} {q : Edges} {z : Array ℕ} {p₀ : Pair}

attribute [local irreducible] tick raise

theorem process_spec (h : Bounded guard e n c g) (w : Ready B n) (b : BoundedRows B n)
    (v : 0 < t) (r : ℕ) (tr : Trace n B g t m a i u q z)
    (left : a.size + credit n B m + 1 ≤ i+p) :
    ∃ m' a' v' d, Cost.untilFrom (fun k y => tick guard (k,y)) p i (r,work e t B u q z) =
        ((r,work e t B m' a' v'),d) ∧ Wave n B g t m a m' a' v' ∧
        d + (141+c)*i + 17*q.size ≤ 7+(158+c)*a'.size := by
  induction p generalizing i u q z with
  | zero =>
    have h := tr.account
    have k := tr.done
    omega
  | succ p ih =>
    by_cases l : i < q.size
    · obtain ⟨j,k,eqn⟩ : ∃ j k, q[i]? = some (j,k) := ⟨_,_,Array.getElem?_eq_some_iff.mpr ⟨l,rfl⟩⟩
      have m₁ := tr.fits (j,k) (Array.mem_iff_getElem?.mpr ⟨i,eqn⟩)
      obtain ⟨m₁',a₁,v₁,d,ex,st,cost⟩ := raise_spec h w tr.size m₁ t q z
      obtain ⟨m₂,a₂,v₂,d₂,ex₂,stop,cost₂⟩ := ih (tr.advance b v eqn st) (by omega)
      refine ⟨m₂,a₂,v₂,d+8+3+d₂,?_,stop,?_⟩
      · have tc := tick_cost guard (y:=work e t B u q z) eqn r
        simp only [Cost.untilFrom,tc,ex,Bool.false_eq_true,ite_false,ex₂]
      rw [Nat.mul_succ] at cost₂
      omega
    · have eqn := Nat.le_antisymm tr.done (Nat.le_of_not_gt l)
      subst i
      refine ⟨u,q,z,7,?_,tr,?_⟩
      · have tc := tick_stop guard (y:=work e t B u q z) (i:=q.size) (Nat.le_refl _) r
        simp only [Cost.untilFrom,tc,ite_true]
      rw [Nat.add_mul,Nat.add_mul]
      omega

theorem run_spec (h : Bounded guard e n c g) (w : Ready B n) (b : BoundedRows B n)
    (v : 0 < t) (f : m.size = n) (seed : Fits a n) :
    ∃ u q z d, run guard (start e t B m a) = (work e t B u q z,d) ∧
      Wave n B g t m a u q z ∧ d ≤ 19+(158+c)*q.size := by
  have left : a.size+credit n B m+1 ≤ 0+fuel B a := by
    have h := credit_bound w m
    unfold fuel
    omega
  obtain ⟨u,q,z,d,ex,tr,pr⟩ := process_spec h w b v (fuel B a) (begin_trace f seed B g t) left
  refine ⟨u,q,z,10+(d+0+1)+1,?_,tr,?_⟩
  · simp only [run,Cost.bind,init_eq,drive,Cost.repeatUntil,ex,ret]
  rw [Nat.mul_zero] at pr
  omega

end GMP.Search.Hub

/-!
# The reverse wave and minimum activated marks
-/

namespace GMP.Search.Hub

open GMP.Cost GMP.Queries.Digit Street Pouch

variable {A : Type} {n i j k t : ℕ} {x : A} {s : Sheet A} {m : Sparse}
  {D D' : System} {L : Links} {a : Edges} {l : List Pair}

variable {B : Sheet ℕ} {g : ℕ → Bool} {v : Array ℕ} {F : Type} {e : F}

variable {guard : Guard F} {c p r : ℕ} {m' : Sparse} {a' : Edges} {v' : Array ℕ}

variable {u : Sparse} {q : Edges} {z : Array ℕ} {p₀ : Pair}

variable {T T' : Links} {i₀ i₁ j₀ j₁ : ℕ}

/-- Arrival relation T is indexed by address and then positive mark. -/
def Extend (T : Links) (i t : ℕ) : Links :=
  fun j y => T j y ∨ (j = i ∧ y = t)

/-- A nonempty mark denotes a reachable activated terminal. -/
def Witness (D : System) (T : Links) (u : Sparse) :=
  ∀ ⦃i⦄, u.value i ≠ 0 → D.on i ∧ ∃ j, T j (u.value i) ∧ D.reaches i j

def Earlier (x y : ℕ) := x ≠ 0 ∧ x ≤ y

def Back (u : Sparse) (i j : ℕ) :=
  u.value j ≠ 0 → Earlier (u.value i) (u.value j)

structure Low (D : System) (T : Links) (m : Sparse) : Prop where
  size : m.size = D.count
  live : ∀ ⦃j y⦄, T j y → D.on j
  legal : Witness D T m
  seed : ∀ ⦃j y⦄, T j y → Earlier (m.value j) y
  order : ∀ ⦃i j⦄, D.link i j → Back m i j

theorem Earlier.trans (h : Earlier i j) (w : Earlier j k) :
    Earlier i k := ⟨h.1,h.2.trans w.2⟩

theorem Low.route (h : Low D T m) (p : D.reaches i j) (v : m.value j ≠ 0) :
    Earlier (m.value i) (m.value j) := by
  induction p with
  | refl => exact ⟨v,le_rfl⟩
  | tail _ e ih => exact (ih (h.order e v).1).trans (h.order e v)

theorem Low.least (h : Low D T m) (p : D.reaches i j)
    (x : T j t) : Earlier (m.value i) t :=
  (h.route p (h.seed x).1).trans (h.seed x)

def Reverse (B : Sheet ℕ) (L : Links) := ∀ i j, j ∈ B.rows i ↔ L j i

theorem reverse_path (h : Reverse B D.link)
    (p : Generated B g #[(i₀,j₀)] i) : D.reaches i j₀ := by
  induction p with
  | seed p m _ =>
    have v : p = (i₀,j₀) := by simpa using m
    rw [v]
    exact .refl
  | next _ e _ ih => exact ih.head ((h _ _).mp e)

theorem Trace.keep (h : Trace n B g t m a i u q z) (d : m.value j ≠ 0) :
    u.value j = m.value j := (h.marks j).resolve_right (fun p => d p.1.1)

theorem Trace.persistence (h : Trace n B g t m a i u q z) (d : m.value j ≠ 0) :
    u.value j ≠ 0 := by rwa [h.keep d]

theorem Wave.reverse (h : Wave n B (fun _ => true) t m #[(i₀,j₀)] u q z)
    (b : Reverse B D.link) (d : Delta m u j) (w : D.link i j) :
    u.value i ≠ 0 :=
  h.hit (p₀:=(j,i)) ((h.tasks _).mpr (.inr ⟨d,(b _ _).mpr w⟩)) rfl

end GMP.Search.Hub

/-!
# A checked activation changes exactly the blank predecessors
-/

namespace GMP.Search.Hub

open GMP.Cost GMP.Queries.Digit Street Pouch

variable {A : Type} {n i j k t : ℕ} {x : A} {s : Sheet A} {m : Sparse}
  {D D' : System} {L : Links} {a : Edges} {l : List Pair}

variable {B : Sheet ℕ} {g : ℕ → Bool} {v : Array ℕ} {F : Type} {e : F}

variable {guard : Guard F} {c p r : ℕ} {m' : Sparse} {a' : Edges} {v' : Array ℕ}

variable {u : Sparse} {q : Edges} {z : Array ℕ} {p₀ : Pair}

variable {T T' : Links} {i₀ i₁ j₀ j₁ : ℕ}

def Last (T : Links) (t : ℕ) := ∀ ⦃j x⦄, T j x → x ≤ t

def all (_ : Unit × ℕ) : Run Bool := ret true

theorem all_expr : Expr Bit all := by certify_cost
theorem all_spec (n : ℕ) : Bounded all () n 0 (fun _ => true) := ⟨fun _ _ => rfl,fun _ _ => le_rfl⟩

theorem Trace.by_last (h : Trace n B g t m a i u q z)
    (w : Low D T m) (f : Last T t) (r : u.value j ≠ 0) :
    Earlier (u.value j) t := by
  refine ⟨r,?_⟩
  rcases h.marks j with e | d
  · rw [e] at r ⊢
    exact f ((w.legal r).2.choose_spec.1)
  exact d.2.2.1.le

theorem System.Safe.origin (w : D.Safe c) (p : D.reaches i j) (v : D.on j) : D.on i := by
  induction p with
  | refl => exact v
  | tail _ e ih => exact ih (w.ends e).1

theorem Low.activate (w : Low D T m) (s : D.Safe c) (b : Reverse B D.link)
    (f : Last T t) (r : D.on j₀)
    (h : Wave D.count B (fun _ => true) t m #[(i₀,j₀)] u q z) :
    Low D (Extend T j₀ t) u := by
  refine ⟨h.size,?_,?_,?_,?_⟩
  · rintro j x (v|⟨rfl,rfl⟩)
    · exact w.live v
    exact r
  · intro i e
    rcases h.marks i with k | d
    · rw [k] at e ⊢
      obtain ⟨y,j,v,p⟩ := w.legal e
      exact ⟨y,j,.inl v,p⟩
    have p := reverse_path b d.2.2.2
    exact ⟨System.Safe.origin s p r,_,.inr ⟨rfl,d.2.2.1⟩,p⟩
  · rintro j y (e|⟨rfl,rfl⟩)
    · rw [h.keep (w.seed e).1]
      exact w.seed e
    have m : (i₀,j) ∈ #[(i₀,j)] := by simp
    exact h.by_last w f (h.hit ((h.tasks _).mpr (.inl m)) rfl)
  intro i j e l
  rcases h.marks j with p | ⟨d,_,p,_⟩
  · rw [p] at l ⊢
    rw [h.keep (w.order e l).1]
    exact w.order e l
  rw [p]
  exact h.by_last w f (h.reverse b d e)

theorem Low.activated (w : Low D T m) (s : D.Safe c) (b : Reverse B D.link)
    (f : Last T t) (r : D.on j₀) (ready : Ready B D.count) (v : 0 < t) (i₀ : ℕ) :
    ∃ u q z d, run all (start () t B m #[(i₀,j₀)]) = (work () t B u q z,d) ∧
      Wave D.count B (fun _ => true) t m #[(i₀,j₀)] u q z ∧
      Low D (Extend T j₀ t) u ∧ d ≤ 19 + 158*q.size := by
  have e : BoundedRows B D.count := fun _ _ l => s.on_bound (s.ends ((b _ _).mp l)).1
  have p : Fits #[(i₀,j₀)] D.count := by simpa [Fits] using s.on_bound r
  obtain ⟨u,q,z,d,h,y,price⟩ := run_spec (all_spec _) ready e v w.size p
  exact ⟨_,_,_,_,h,y,w.activate s b f r y,price⟩

end GMP.Search.Hub

