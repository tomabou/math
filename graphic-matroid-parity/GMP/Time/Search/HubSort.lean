import GMP.Time.Search.HubActivate

/-!
# Marks witnessed during a single arc insertion
-/

namespace GMP.Search.Hub

open GMP.Cost GMP.Queries.Digit Street Pouch

variable {A : Type} {n i j k t : ℕ} {x : A} {s : Sheet A} {m : Sparse}
  {D D' : System} {L : Links} {a : Edges} {l : List Pair}

variable {B : Sheet ℕ} {g : ℕ → Bool} {v : Array ℕ} {F : Type} {e : F}

variable {guard : Guard F} {c p r : ℕ} {m' : Sparse} {a' : Edges} {v' : Array ℕ}

variable {u : Sparse} {q : Edges} {z : Array ℕ} {p₀ : Pair}

variable {T T' : Links} {i₀ i₁ j₀ j₁ : ℕ}

/-- A path to a previously active sink through a new vertex has no old predecessor. -/
theorem isolate (e : D.Grows D' c L) (u : D'.link i j)
    (p : D'.reaches j k) (s : D.on k) (t : D.on i) : D.on j :=
  e.young (e.after.ends u).2 ((e.after.arc u p).trans_lt (max_lt
    (by rw [(e.old t).2]; exact e.before.clock t)
    (by rw [(e.old s).2]; exact e.before.clock s)))

theorem yesterday (e : D.Grows D' c L) (p : D.on i) : D'.birth i < c :=
  (e.old p).2.symm ▸ e.before.clock p

theorem today (e : D.Grows D' c L) (w : D'.on i) (x : ¬ D.on i) : D'.birth i = c := by
  have u := e.after.clock w
  have y := mt (e.young w) x
  omega

theorem by_phase (e : D.Grows D' c L) (p : D'.link i j)
    (x : ¬ D.on i) (y : ¬ D.on j) : D'.level i < D'.level j :=
  e.after.tie p ((today e (e.after.ends p).1 x).trans (today e (e.after.ends p).2 y).symm)

theorem new_edge (e : D.Grows D' c L) (p : L i j) : D'.link i j :=
  (e.links i j).mpr (.inr p)

theorem prior_route (e : D.Grows D' c L) (p : D.reaches i j) : D'.reaches i j := by
  induction p with
  | refl => exact .refl
  | tail _ u ih => exact ih.tail ((e.links _ _).mpr (.inl u))

structure Painting (D D' : System) (T : Links) (m u : Sparse) : Prop where
  size : u.size = D'.count
  legal : Witness D' T u
  prior : ∀ ⦃i⦄, D.on i → u.value i = m.value i

theorem paint_begin (e : D.Grows D' c L) (w : Low D T m) : Painting D D' T m m := by
  refine ⟨by rw [w.size,System.count,System.count,e.same],?_,fun _ _ => rfl⟩
  intro i l
  obtain ⟨a,j,q,p⟩ := w.legal l
  exact ⟨(e.old a).1,_,q,prior_route e p⟩

theorem Painting.terminal (h : Painting D D' T m u) (e : D.Grows D' c L)
    (w : Low D T m) (p : L i j) (k : u.value j ≠ 0) : ¬ D.on i := by
  intro a
  obtain ⟨_,v,z,t⟩ := h.legal k
  have y := isolate e (new_edge e p) t (w.live z) a
  exact (e.date p).elim (yesterday e a).ne (yesterday e y).ne

theorem Painting.safe (h : Painting D D' T m u) (e : D.Grows D' c L)
    (w : Low D T m) (p : D'.link i j) (k : u.value j ≠ 0)
    (z : ¬ D.on j) : D'.level i < D'.level j := by
  obtain ⟨_,v,r,t⟩ := h.legal k
  exact by_phase e p (fun a => z (isolate e p t (w.live r) a)) z

end GMP.Search.Hub

/-!
# Minimum of two positive marks with zero as blank
-/

namespace GMP.Search.Hub

open GMP.Cost GMP.Queries.Digit Street Pouch

variable {A : Type} {n i j k t : ℕ} {x : A} {s : Sheet A} {m : Sparse}
  {D D' : System} {L : Links} {a : Edges} {l : List Pair}

variable {B : Sheet ℕ} {g : ℕ → Bool} {v : Array ℕ} {F : Type} {e : F}

variable {guard : Guard F} {c p r : ℕ} {m' : Sparse} {a' : Edges} {v' : Array ℕ}

variable {u : Sparse} {q : Edges} {z : Array ℕ} {p₀ : Pair}

variable {T T' : Links} {i₀ i₁ j₀ j₁ : ℕ}

def lower (z : Pair) : Run ℕ :=
  Cost.branch (Cost.eq z.2 0) (fun _ => ret z.1)
    (fun _ => Cost.branch (Cost.eq z.1 0) (fun _ => ret z.2)
      (fun _ => Cost.branch (Cost.lt z.2 z.1) (fun _ => ret z.2) (fun _ => ret z.1)))

def relax (z : Pair × Sparse) : Run Sparse :=
  Cost.bind (Sparse.probe (z.2,z.1.1)) fun x =>
  Cost.bind (Sparse.probe (z.2,z.1.2)) fun y =>
  Cost.bind (lower (x,y)) fun t =>
  Sparse.setAt (z.2,z.1.1,t)

def newMark (u : Sparse) (i j : ℕ) := (lower (u.value i,u.value j)).1
def lowered (u : Sparse) (i j : ℕ) := update u i (newMark u i j)

theorem lower_expr : Expr Bit lower := by certify_cost

theorem relax_checked : Checked Bit relax := by
  certify_cost [Sparse.probe_checked (F:=Bit),lower_expr,Sparse.setAt_checked (F:=Bit)]

theorem lower_cost (i j : ℕ) : (lower (i,j)).2 ≤ 6 := by
  simp only [lower,Cost.branch,Cost.eq,Cost.lt,ret,decide_eq_true_eq]
  split_ifs <;> omega

theorem relaxed (p : i < u.size) (j : ℕ) :
    (relax ((i,j),u)).1 = lowered u i j ∧ (relax ((i,j),u)).2 ≤ 93 := by
  have t := lower_cost (u.value i) (u.value j)
  simp only [relax,Cost.bind,Sparse.probe_eq,set_eq p]
  exact ⟨rfl,by omega⟩

theorem newMark_eq (u : Sparse) (i j : ℕ) :
    (newMark u i j = u.value i ∨ newMark u i j = u.value j) ∧
    (u.value i ≠ 0 → Earlier (newMark u i j) (u.value i)) ∧
    (u.value j ≠ 0 → Earlier (newMark u i j) (u.value j)) := by
  simp only [newMark,lower,Cost.branch,Cost.eq,Cost.lt,ret,Earlier,decide_eq_true_eq]
  split_ifs <;> omega

theorem lowered_at (p : i < u.size) (j : ℕ) :
    (lowered u i j).value i = newMark u i j := update_at p _

theorem lowered_else (p : i < u.size) (j : ℕ) (d : i ≠ k) :
    (lowered u i j).value k = u.value k := update_other p _ d

theorem lowered_before (p : i < u.size) (j : ℕ) (e : u.value k ≠ 0) :
    Earlier ((lowered u i j).value k) (u.value k) := by
  by_cases h : i = k
  · subst k
    rw [lowered_at p]
    exact (newMark_eq ..).2.1 e
  rw [lowered_else p j h]
  exact ⟨e,le_rfl⟩

theorem lowered_ok (p : i < u.size) (j : ℕ) : Back (lowered u i j) i j := by
  by_cases k : i = j
  · subst j
    exact fun v => ⟨v,le_rfl⟩
  unfold Back
  rw [lowered_else p _ k,lowered_at p]
  exact (newMark_eq ..).2.2

theorem lowered_credit (p : i < n) (q : u.size = n) (j : ℕ) (B : Sheet ℕ) :
    credit n B (lowered u i j) ≤ credit n B u := by
  have h := credit_set p q (newMark u i j) B
  have l := (newMark_eq u i j).2.1
  unfold Earlier at l
  simp only [owing,update_at (q ▸ p : i < u.size)] at h
  unfold lowered
  split_ifs at h <;> omega

end GMP.Search.Hub

/-!
# One relaxation preserves all earlier reverse-topological rows
-/

namespace GMP.Search.Hub

open GMP.Cost GMP.Queries.Digit Street Pouch

variable {A : Type} {n i j k t : ℕ} {x : A} {s : Sheet A} {m : Sparse}
  {D D' : System} {L : Links} {a : Edges} {l : List Pair}

variable {B : Sheet ℕ} {g : ℕ → Bool} {v : Array ℕ} {F : Type} {e : F}

variable {guard : Guard F} {c p r : ℕ} {m' : Sparse} {a' : Edges} {v' : Array ℕ}

variable {u : Sparse} {q : Edges} {z : Array ℕ} {p₀ : Pair}

variable {T T' : Links} {i₀ i₁ j₀ j₁ : ℕ}

theorem Painting.legal_mark (h : Painting D D' T m u) (e : D.Grows D' c L)
    (p : L i j) : i < u.size := by
  rw [h.size]
  exact e.after.on_bound (e.after.ends (new_edge e p)).1

theorem Painting.step (h : Painting D D' T m u) (e : D.Grows D' c L)
    (w : Low D T m) (p : L i j) : Painting D D' T m (lowered u i j) := by
  have k := h.legal_mark e p
  refine ⟨(update_size ..).trans h.size,?_,?_⟩
  · intro a x
    by_cases t : i = a
    · subst a
      rw [lowered_at k] at x ⊢
      rcases (newMark_eq u i j).1 with f | f
      · rw [f] at x ⊢
        exact h.legal x
      rw [f] at x ⊢
      obtain ⟨_,b,m',r⟩ := h.legal x
      exact ⟨(e.after.ends (new_edge e p)).1,_,m',r.head (new_edge e p)⟩
    rw [lowered_else k _ t] at x ⊢
    exact h.legal x
  intro a x
  by_cases t : i = a
  · subst a
    have y : u.value j = 0 := by_contra (fun r => h.terminal e w p r x)
    rw [lowered_at k,newMark,y]
    exact h.prior x
  rw [lowered_else k _ t,h.prior x]

theorem Painting.preserve (h : Painting D D' T m u) (e : D.Grows D' c L)
    (w : Low D T m) (p : L i j) (f : L i₀ j₀) (prior : Back u i₀ j₀)
    (a : D'.level i ≤ D'.level i₀) : Back (lowered u i j) i₀ j₀ := by
  have x := h.legal_mark e p
  have h' := h.step e w p
  intro z
  have v : (lowered u i j).value j₀ = u.value j₀ := by
    by_cases q : i = j₀
    · subst j₀
      by_cases y : D.on i
      · exact (h'.prior y).trans (h.prior y).symm
      exact False.elim (a.not_gt (h'.safe e w (new_edge e f) z y))
    exact lowered_else x j q
  rw [v] at z ⊢
  exact (lowered_before x j (prior z).1).trans (prior z)

theorem Painting.finish (h : Painting D D' T m u) (e : D.Grows D' c L)
    (w : Low D T m) (p : ∀ i j, L i j → Back u i j) : Low D' T u := by
  refine ⟨h.size,fun _ _ x => (e.old (w.live x)).1,h.legal,?_,?_⟩
  · intro i y x
    rw [h.prior (w.live x)]
    exact w.seed x
  intro i j x
  rcases (e.links _ _).mp x with a | a
  · unfold Back
    rw [h.prior (e.before.ends a).1,h.prior (e.before.ends a).2]
    exact w.order a
  exact p _ _ a

end GMP.Search.Hub

/-!
# All relaxations of one atomic insertion
-/

namespace GMP.Search.Hub

open GMP.Cost GMP.Queries.Digit Street Pouch

variable {A : Type} {n i j k t : ℕ} {x : A} {s : Sheet A} {m : Sparse}
  {D D' : System} {L : Links} {a : Edges} {l : List Pair}

variable {B : Sheet ℕ} {g : ℕ → Bool} {v : Array ℕ} {F : Type} {e : F}

variable {guard : Guard F} {c p r : ℕ} {m' : Sparse} {a' : Edges} {v' : Array ℕ}

variable {u : Sparse} {q : Edges} {z : Array ℕ} {p₀ : Pair}

variable {T T' : Links} {i₀ i₁ j₀ j₁ : ℕ}

def slot (D : System) (x : Pair) := D.tiers-1-D.level x.1

def slotKey (x : Dimensions × Pair) :=
  Cost.bind (classify (x.1,x.2.1)) fun k =>
  Cost.bind (Cost.add x.1.2.1 5) fun u =>
  Cost.sub u k

theorem slot_expr : Expr Bit slotKey := by certify_cost [classify_expr]

theorem slot_keys (s : D.Safe c) (h : ∀ p ∈ l, D.link p.1 p.2) :
    Keys slotKey D.dim (slot D) D.tiers 817 l := by
  refine ⟨fun _ _ => rfl,?_,?_⟩
  · intro x u
    have t := s.read (s.ends (h x u)).1
    simp only [slotKey,Cost.bind,Cost.add,Cost.sub]
    omega
  intro x _
  unfold slot System.tiers
  omega

theorem slot_order (s : D.Safe c) (h : D.link i j) (y : D.link i₀ j₀)
    (p : slot D (i,j) ≤ slot D (i₀,j₀)) : D.level i₀ ≤ D.level i := by
  have u := s.phase (s.ends h).1
  have v := s.phase (s.ends y).1
  simp only [slot] at p
  omega

def First (D : System) (x : Pair) (l : List Pair) :=
  ∀ y ∈ l, slot D x ≤ slot D y

theorem paint_many (e : D.Grows D' c L) (w : Low D T m) (h : Painting D D' T m u)
    (sort : l.Pairwise (fun x y => slot D' x ≤ slot D' y))
    (ok : ∀ x ∈ l, L x.1 x.2) (B : Sheet ℕ) :
    ∃ q d, Each.applyAll relax l u = (q,d) ∧ d ≤ 94*l.length ∧
      Painting D D' T m q ∧ credit D'.count B q ≤ credit D'.count B u ∧
      (∀ i j, (i,j) ∈ l → Back q i j) ∧
      (∀ i j, L i j → First D' (i,j) l → Back u i j → Back q i j) := by
  induction l generalizing u with
  | nil => exact ⟨u,0,rfl,le_rfl,h,le_rfl,fun _ _ h => False.elim (List.not_mem_nil h),
      fun _ _ _ _ k => k⟩
  | cons x l ih =>
    rcases x with ⟨i,j⟩
    have p : L i j := ok _ (.head _)
    have z := h.legal_mark e p
    obtain ⟨f,y⟩ := List.pairwise_cons.mp sort
    obtain ⟨q,d,t,v,a,b,c,g⟩ := ih (h.step e w p) y (fun _ l => ok _ (.tail _ l))
    obtain ⟨t',price⟩ := relaxed z j
    refine ⟨q,(relax ((i,j),u)).2+d+1,?_,?_,a,b.trans (lowered_credit (h.size ▸ z) h.size j B),?_,?_⟩
    · simp only [Each.applyAll,Cost.bind,t',t]

    · rw [List.length_cons]
      omega
    · intro r s mem
      rcases List.mem_cons.mp mem with xy | y
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj xy
        exact g _ _ p f (lowered_ok z _)
      exact c _ _ y
    intro r s e₀ before l₀
    exact g _ _ e₀ (fun _ k => before _ (.tail _ k))
      (h.preserve e w p e₀ l₀ (slot_order e.after (new_edge e e₀) (new_edge e p) (before _ (.head _))))

end GMP.Search.Hub

/-!
# A complete atomic update of the minimum marks
-/

namespace GMP.Search.Hub

open GMP.Cost GMP.Queries.Digit Street Pouch

variable {A : Type} {n i j k t : ℕ} {x : A} {s : Sheet A} {m : Sparse}
  {D D' : System} {L : Links} {a : Edges} {l : List Pair}

variable {B : Sheet ℕ} {g : ℕ → Bool} {v : Array ℕ} {F : Type} {e : F}

variable {guard : Guard F} {c p r : ℕ} {m' : Sparse} {a' : Edges} {v' : Array ℕ}

variable {u : Sparse} {q : Edges} {z : Array ℕ} {p₀ : Pair}

variable {T T' : Links} {i₀ i₁ j₀ j₁ : ℕ}

def byLevel (z : Dimensions × Edges) :=
  Cost.bind (Cost.add z.1.2.1 6) fun t =>
  Pouch.sort slotKey (0,0) ((z.1,t),z.2)

def sweep := Each.run relax (0,0)

def install (z : (Dimensions × Edges) × Sparse) : Run (Edges × Sparse) :=
  Cost.bind (Cost.frame byLevel (z.2,z.1)) fun w =>
  sweep (w.2.2,w.1)

theorem byLevel_checked : Checked Bit byLevel := by
  certify_cost [sort_checked (0,0) (.pair .index .index) slot_expr]

theorem sweep_checked : Checked Bit sweep := Each.checked (.pair .index .index) relax_checked _

theorem install_checked : Checked Bit install := by certify_cost [byLevel_checked,sweep_checked]

theorem ordering (e : D.Grows D' c L) (s : Lists a.toList L) :
    ∃ q d, byLevel (D.dim,a) = ((D.dim,q),d) ∧
      q.size = a.size ∧ Lists q.toList L ∧
      q.toList.Pairwise (fun x y => slot D' x ≤ slot D' y) ∧
      d ≤ 104+62*D.tiers+1117*a.size := by
  have k := slot_keys (l:=a.toList) e.after (fun x h => new_edge e ((s _ _).mp h))
  have u := group_perm k.small
  obtain ⟨d,j,y⟩ := sort_spec (0,0) k
  refine ⟨(group (slot D') D'.tiers a.toList).toArray,1+d+1,?_,?_,?_,?_,?_⟩
  · rw [← e.same]
    simp only [byLevel,Cost.bind,Cost.add,← show D'.tiers = D'.dim.2.1+6 from rfl,j]
  · rw [List.size_toArray,u.length_eq,Array.length_toList]
  · rw [List.toList_toArray]
    exact fun i j => u.mem_iff.trans (s i j)
  · rw [List.toList_toArray]
    exact group_ordered ..
  have v : D'.tiers = D.tiers := by rw [System.tiers,System.tiers,e.same]
  omega

attribute [local irreducible] byLevel

theorem install_spec (e : D.Grows D' c L) (s : Lists a.toList L)
    (w : Low D T m) (B : Sheet ℕ) :
    ∃ q u d, install ((D.dim,a),m) = ((q,u),d) ∧
      q.size = a.size ∧ Lists q.toList L ∧ Low D' T u ∧
      (∀ i, D.on i → u.value i = m.value i) ∧
      credit D.count B u ≤ credit D.count B m ∧
      d ≤ 109+62*D.tiers+1214*a.size := by
  obtain ⟨q,d,h,len,v,j,p⟩ := ordering e s
  obtain ⟨u,d',y,r,t,b,f,_⟩ := paint_many e w (paint_begin e w) j (fun _ z => (v _ _).mp z) B
  refine ⟨q,u,d+(d'+4+3*q.size)+1,?_,len,v,t.finish e w (fun i j l => f i j ((v i j).mpr l)),
    fun _ z => t.prior z,?_,?_⟩
  · simp only [install,Cost.bind,Cost.frame,h,sweep,Each.run_eq,y]
  · rwa [System.count,e.same] at b
  rw [Array.length_toList] at r
  omega

end GMP.Search.Hub

