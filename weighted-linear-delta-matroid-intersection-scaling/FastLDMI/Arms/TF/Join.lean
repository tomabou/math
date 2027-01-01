import FastLDMI.Arms.TF.Assemble

/-! # Find the selected position in a block

Scan every address in the child using the recovered bit mask. A scalar
index is sufficient since at most one position in the block is selected.
-/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.TF
open Dag Polar

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h : V → V} {B : Matrix V V K} {f g x y r : V → K} {A : Site V K}
    {s t u q : Finset V} {n m l o c : ℕ}
    {F : Book V K m} {E : Engine V K} {U : List (Entry V K)}
    {P L R : List (Band (Fin n) V K)} {X Y : Band (Fin n) V K}
    {v : Fin n → V → K} {d : Fin n → Finset V}
    {a b w : Finset (Fin n)} {i j : Fin n} {C : Board (Fin n) K}

open Scalar

def testSlot (a : Finset (Fin n)) (i : ℕ) : Prop := ∃ j ∈ a, j.val = i

instance slotDec (a : Finset (Fin n)) (i : ℕ) : Decidable (testSlot a i) :=
  if h : i < n then
    if m : (⟨i,h⟩ : Fin n) ∈ a then isTrue ⟨_,m,rfl⟩
    else isFalse (fun ⟨j,b,e⟩ => m ((show j = ⟨i,h⟩ from Fin.ext e) ▸ b))
  else isFalse (fun ⟨j,_,e⟩ => h (e ▸ j.isLt))

def seek (a : Finset (Fin n)) (l m : ℕ) : ℕ → Measured (Option ℕ)
  | 0 => ⟨none,steps [.read,.jump,.write]⟩
  | k+1 =>
    let b := seek a l m k
    let addr := l+m-k
    let t := steps [.read,.jump,.read,.jump,.read,.read,.add,.read,.add,.read,
      .jump,.read,.read,.jump,.write]
    ⟨if testSlot a addr then some k else b.result,b.time+t⟩

theorem seek_time (a : Finset (Fin n)) (l m k : ℕ) :
    (seek a l m k).time ≤ 20*(k+1) := by
  induction k with
  | zero => simp [seek,steps]
  | succ k ih => simp only [seek,steps,List.length_cons,List.length_nil];omega

theorem seek_none {k : ℕ} :
    (seek a l m k).result = none ↔ ∀ j < k, ¬testSlot a (l+m-j) := by
  induction k with
  | zero => simp [seek]
  | succ k ih =>
    rw [seek]
    by_cases y : testSlot a (l+m-k)
    · simp [y]; exact ⟨k,by omega,y⟩
    simp only [if_neg y,ih]
    exact ⟨fun z j e => (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ e)).elim (z j)
      (fun h => h.symm ▸ y),fun z j e => z _ (by omega)⟩

theorem seek_some {k u : ℕ} (y : (seek a l m k).result = some u) :
    u < k ∧ testSlot a (l+m-u) := by
  induction k with
  | zero => simp [seek] at y
  | succ k ih =>
    rw [seek] at y
    by_cases h : testSlot a (l+m-k)
    · simp [h] at y;subst u;exact ⟨by omega,h⟩
    rw [if_neg h] at y
    exact ⟨Nat.lt_succ_of_lt (ih y).1,(ih y).2⟩

omit [Fintype V] [DecidableEq V] [Field K] in
theorem Positions.seek {pos : Fin m → Fin n} (z : Positions l X pos)
    (b : Disjoint a X.via) : (TF.seek a l m m).result = none := by
  rw [seek_none]
  rintro j h ⟨i,n,k⟩
  exact disjoint_left.mp b n ((z.via _).mpr (by omega))

omit [Fintype V] [DecidableEq V] [Field K] in
theorem Positions.one {pos : Fin m → Fin n} (z : Positions l X pos)
    (b : Disjoint a X.via) (q : Fin m) :
    (TF.seek (insert (pos q) a) l m m).result = some q.val := by
  cases e : (TF.seek (insert (pos q) a) l m m).result with
  | none => exact ((seek_none.mp e) _ q.isLt ⟨_,mem_insert_self _ _,z.atSlot _⟩).elim
  | some i =>
    obtain ⟨u,j,y,k⟩ := seek_some e
    rcases mem_insert.mp y with rfl|m
    · rw [z.atSlot] at k
      congr;omega
    exact (disjoint_left.mp b m ((z.via _).mpr (by omega))).elim

end FastLDMI.Arms.TF

/-! # Collect the chosen child selections -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.TF
open Dag Polar

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h : V → V} {B : Matrix V V K} {f g x y r : V → K} {A : Site V K}
    {s t u q : Finset V} {n m l o c : ℕ}
    {F : Book V K m} {E : Engine V K} {U : List (Entry V K)}
    {P L R : List (Band (Fin n) V K)} {X Y : Band (Fin n) V K}
    {v : Fin n → V → K} {d : Fin n → Finset V}
    {a b w : Finset (Fin n)} {i j : Fin n} {C : Board (Fin n) K}

open Scalar

def sameFrom (l : ℕ) (a b : Finset (Fin n)) := ∀ i : Fin n, l ≤ i.val → (i ∈ a ↔ i ∈ b)

theorem sameFrom.seek (p : sameFrom l w a) {k : ℕ} (b : k ≤ m) :
    (TF.seek w l m k).result = (TF.seek a l m k).result := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have z : testSlot w (l+m-k) ↔ testSlot a (l+m-k) := by
      exact ⟨fun ⟨j,u,e⟩ => ⟨j,(p j (by omega)).mp u,e⟩,
        fun ⟨j,u,e⟩ => ⟨j,(p j (by omega)).mpr u,e⟩⟩
    simp only [TF.seek,z,ih (by omega)]

theorem sameFrom.later (p : sameFrom l w a) (e : l ≤ o) : sameFrom o w a :=
  fun i k => p i (e.trans k)

theorem sameFrom.tail (p : sameFrom l w (insert i a)) (e : l ≤ o) (z : i.val < o) :
    sameFrom o w a := by
  intro j k
  have g : j ≠ i := by intro q;subst j;omega
  rw [p j (e.trans k),mem_insert,or_iff_right g]

def costFind (w : Finset (Fin n)) (l m : ℕ) :=
  (seek w l m m).time + steps [.read,.jump,.read,.read,.add,.add,.jump,.read,.jump,.read,.jump]

inductive Collect (w : Finset (Fin n)) :
    ℕ → List (Entry V K) → List V → ℕ → Prop
  | nil {l} : Collect w l [] [] (steps [.read,.jump,.write])
  | skip {l t q u U} :
      (seek w l u.api.width u.api.width).result = none →
      Collect w (l+(u.api.width+1)) U q t →
      Collect w l (u :: U) q (costFind w l u.api.width+t)
  | take {l t q u U i a b} :
      (seek w l u.api.width u.api.width).result = some i →
      u.api.fetch i a b →
      Collect w (l+(u.api.width+1)) U q t →
      Collect w l (u :: U) (a ++ q)
        (costFind w l u.api.width+t+steps [.read,.jump,.read,.jump]+b+emitCost a)

omit [Fintype V] [DecidableEq V] [Field K] in
theorem apart (z : Aligned (X :: P)) (k : Available a P) : Disjoint a X.via :=
  disjoint_left.mpr fun _ h m => k.out z m h

theorem Pack.collect {D : List (Slot V K)}
    (z : Pack h B c v d l U P) (k : Virtual B v P a D) (y : sameFrom l w a) :
    ∃ q t, Collect w l U q t := by
  induction z generalizing a D with
  | nil => exact ⟨_,_,.nil⟩
  | @cons l U P X api m F pos p g r b t ih =>
    have j : Aligned (X :: P) := (Pack.cons p g r b t).aligned
    have e := y.seek (m := m) le_rfl
    cases k with
    | skip q =>
      rw [r.seek (apart j q.available)] at e
      obtain ⟨s,l,m⟩ := ih q (y.later (Nat.le_add_right _ _))
      exact ⟨_,_,Collect.skip (u := ⟨X.site.pivot,api⟩) (by simpa [g.size] using e)
        (by simpa [g.size] using m)⟩
    | take a q =>
      obtain ⟨i,rfl⟩ := (r.hit _).mp a
      rw [r.one (apart j q.available)] at e
      obtain ⟨s,b,u⟩ := g.exists_fetch i
      obtain ⟨s,l,m⟩ := ih q (y.tail (Nat.le_add_right _ _) (by rw [r.atSlot];omega))
      exact ⟨_,_,Collect.take (u := ⟨X.site.pivot,api⟩) (by simpa [g.size] using e) u
        (by simpa [g.size] using m)⟩

end FastLDMI.Arms.TF

/-! # Time and output list of collection -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.TF
open Dag Polar

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h : V → V} {B : Matrix V V K} {f g x y r : V → K} {A : Site V K}
    {s t u q : Finset V} {n m l o c : ℕ}
    {F : Book V K m} {E : Engine V K} {U : List (Entry V K)}
    {P L R : List (Band (Fin n) V K)} {X Y : Band (Fin n) V K}
    {v : Fin n → V → K} {d : Fin n → Finset V}
    {a b w : Finset (Fin n)} {i j : Fin n} {C : Board (Fin n) K}


theorem costFind_bound (w : Finset (Fin n)) (l m : ℕ) :
    costFind w l m ≤ 40*(m+1) := by
  have t := seek_time w l m m
  unfold costFind
  simp only [steps,List.length_cons,List.length_nil]
  omega

theorem collect_bound {t u a b d : ℕ} (h : t ≤ (c+100)*a^2+3)
    (k : u ≤ c*(b+1)^2) (e : d ≤ b+1) (w : Finset (Fin n)) (l : ℕ) :
    costFind w l b+t+4+u+(2+5*d) ≤ (c+100)*(b+1+a)^2+3 := by
  have z := costFind_bound w l b
  ring_nf at *
  omega

theorem Pack.collected {D : List (Slot V K)} {q : List V} {total : ℕ}
    (z : Pack h B c v d l U P) (k : Virtual B v P a D) (y : sameFrom l w a)
    (j : March h B s (sites P) ∅) (e : Collect w l U q total) :
    q.Nodup ∧ q.toFinset = gather d a ∧ total ≤ (c+100)*(width U)^2+3 := by
  induction z generalizing s a D q total with
  | nil =>
    cases e;cases k;simp [steps,width,gather]
  | @cons l U P X api m F pos p g r b t ih =>
    have o : Aligned (X :: P) := (Pack.cons p g r b t).aligned
    have a₁ := y.seek (m := m) le_rfl
    obtain ⟨s,_,rfl,cross,march⟩ := j.step
    cases k with
    | skip k =>
      rw [r.seek (apart o k.available)] at a₁
      cases e with
      | skip _ q =>
        simp only [g.size] at q ⊢
        obtain ⟨u,v,w'⟩ := ih k (y.later (Nat.le_add_right _ _)) march q
        refine ⟨u,v,?_⟩
        rw [width,g.size]
        have z := costFind_bound w l m
        ring_nf at *
        omega
      | take a _ _ => simp [g.size,a₁] at a
    | @take P' a D _ i h k =>
      obtain ⟨u,rfl⟩ := (r.hit _).mp h
      rw [r.one (apart o k.available)] at a₁
      cases e with
      | skip a _ => simp [g.size,a₁] at a
      | @take _ amt tail _ _ i q b' a v' c' =>
        simp only [g.size,a₁,Option.some.injEq] at a
        subst i
        simp only [g.size] at c' ⊢
        obtain ⟨z,t',h'⟩ := ih k (y.tail (Nat.le_add_right _ _) (by rw [r.atSlot];omega)) march c'
        obtain ⟨c₁,c₂,c₃⟩ := g.fetch_spec u _ _ v'
        have w₁ : Disjoint q.toFinset tail.toFinset := by
          rw [c₂,t']
          exact cross.disjoint.mono (p.pick _).sub
            ((k.available.decoded t.ready march).trans sdiff_subset)
        have d₁ : q.length ≤ m+1 := by
          rw [← List.toFinset_card_of_nodup c₁,c₂,p.dim]
          exact card_le_card (p.pick _).sub
        refine ⟨List.nodup_append'.mpr ⟨c₁,z,?_⟩,?_,?_⟩
        · exact fun {_} hx hy => disjoint_left.mp w₁ (by simpa using hx) (by simpa using hy)
        · rw [List.toFinset_append,c₂,t',gather_insert,b.sel]
        rw [width,g.size,emitCost_eq]
        exact collect_bound h' c₃ d₁ w l

end FastLDMI.Arms.TF

/-! # Collection may recurse in at most one label of each child -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.TF
open Dag Polar

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h : V → V} {B : Matrix V V K} {f g x y r : V → K} {A : Site V K}
    {s t u q : Finset V} {n m l o c : ℕ}
    {F : Book V K m} {E : Engine V K} {U : List (Entry V K)}
    {P L R : List (Band (Fin n) V K)} {X Y : Band (Fin n) V K}
    {v : Fin n → V → K} {d : Fin n → Finset V}
    {a b w : Finset (Fin n)} {i j : Fin n} {C : Board (Fin n) K}


variable {T : List (Fin n × Fin n)} {J : List (Label (Fin n) K)}
    {G : Book V K J.length} {k : Fin J.length} {O : Order (Fin n)}

theorem Plan.path (p : Plan h B A v d P C T) {x : Fin n × Fin n}
    (z : x ∈ T) (f : Two (cols C v g) w (cols C v g x.1) (cols C v g x.2)) :
    ∃ D, Virtual B v P (insert x.2 w) D := by
  obtain ⟨X,m,y,i⟩ := (p.schedule.tags _).mp z
  obtain ⟨L,R,rfl⟩ := List.append_of_mem m
  rw [y] at f
  have q := p.grid.toScreen
  obtain ⟨D,u,_⟩ := render (p.grid.upper _) q.front p.grid.aligned.split.1
    (q.reflect X.head) (q.reflect (Band.mem i))
    (q.bound X.head) (q.bound (Band.mem i)) f
  have z := (u.last i).pad R
  rw [List.append_assoc,List.singleton_append] at z
  exact ⟨_,z⟩

variable [DecidableEq K]

theorem Complete.path (p : Complete h B A v d P C T J G)
    (z : Recover O C (J.get k) w m) :
    ∃ D, Virtual B v P (insert (J.get k).1.2 w) D := by
  obtain ⟨r,y⟩ := p.rule.usable k
  obtain ⟨⟨a,b,e,_⟩,q,_⟩ := z.sound (p.grid.upper _) p.printed (p.lead y)
  exact p.toPlan.path (g := r) (x := (J.get k).1) (by rw [e];simp) q.two

end FastLDMI.Arms.TF

/-! # The two closures created when joining prepared children -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.TF
open Dag Polar

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h : V → V} {B : Matrix V V K} {f g x y r : V → K} {A : Site V K}
    {s t u q : Finset V} {n m l o c : ℕ}
    {F : Book V K m} {E : Engine V K} {U : List (Entry V K)}
    {P L R : List (Band (Fin n) V K)} {X Y : Band (Fin n) V K}
    {v : Fin n → V → K} {d : Fin n → Finset V}
    {a b w : Finset (Fin n)} {i j : Fin n} {C : Board (Fin n) K}

variable [DecidableEq K] {T : List (Fin n × Fin n)} {J : List (Label (Fin n) K)}
    {G : Book V K J.length} {k : Fin J.length} {O : Order (Fin n)}
open Scalar

def applyAll (U : List (Entry V K)) (J : List (Label (Fin n) K)) (r : V → K) :
    Measured (List K) :=
  let a := fill n U r
  let b := evaluate a.result J
  ⟨b.result,a.time+b.time+steps [.read,.jump,.read,.jump,.read,.write]⟩

def recoverCost (J : List (Label (Fin n) K)) :=
  emitCost J+steps [.read,.jump,.read,.read,.jump,.read,.read,.read,.write,.jump]

inductive Retrieve (U : List (Entry V K)) (O : Order (Fin n))
    (C : Board (Fin n) K) (J : List (Label (Fin n) K)) :
    ℕ → List V → ℕ → Prop
  | atIndex {k : Fin J.length} {w b q t} :
      Recover O C (J.get k) w b →
      Collect (insert (J.get k).1.2 w) 0 U q t →
      Retrieve U O C J k.val q (recoverCost J+b+t)

def joined (U : List (Entry V K)) (O : Order (Fin n))
    (C : Board (Fin n) K) (J : List (Label (Fin n) K)) : Engine V K :=
  ⟨J.length,applyAll U J,Retrieve U O C J⟩

omit [DecidableEq K] in
theorem Complete.tally
    (u : Complete h B A v d P C T J G) : n = J.length + 1 := by
  have m := u.dim
  rw [Fintype.card_fin,← u.rule.dim] at m
  exact m

omit [DecidableEq K] in
theorem Pack.joined_time (z : Pack h B c v d 0 U P)
    (u : Complete h B A v d P C T J G) (r : V → K) :
    (applyAll U J r).time ≤ (c+150000000)*(J.length+1) := by
  have v := (u.eval r).2
  have k := z.fill_time r
  have b := u.tally
  simp only [applyAll,z.fill,steps,List.length_cons,List.length_nil]
  rw [← u.rule.dim] at v
  have k₁ := k.trans (show (c+50)*n+15 ≤ (c+50)*(J.length+1)+15 by rw [← b])
  have h : 2 < J.length+1 := u.rule.dim.symm ▸ u.large
  ring_nf at *
  omega

theorem Pack.found (z : Pack h B c v d 0 U P)
    (u : Complete h B A v d P C T J G)
    (o : Order (Fin n)) (k : Fin J.length) :
    ∃ q t, Retrieve U o C J k.val q t := by
  obtain ⟨w,b,e⟩ := u.recover o k
  obtain ⟨D,p⟩ := u.path e
  obtain ⟨q,t,m⟩ := z.collect p (w := insert (J.get k).1.2 w) (fun _ _ => Iff.rfl)
  exact ⟨q,_,.atIndex e m⟩

theorem Pack.fetch_spec (z : Pack h B c v d 0 U P)
    (u : Complete h B A v d P C T J G)
    {q : List V} (p : Retrieve U O C J k.val q m) :
    q.Nodup ∧ q.toFinset = G.pick k ∧ m ≤ (c+150000000)*(J.length+1)^2 := by
  generalize eq : k.val = i at p
  cases p with
  | @atIndex j w b q t e r =>
    have y : j = k := Fin.ext eq.symm
    subst j
    obtain ⟨D,p⟩ := u.path e
    obtain ⟨s,y,l⟩ := z.collected p (fun _ _ => Iff.rfl) u.slice.march r
    obtain ⟨m,o⟩ := u.recovered e
    refine ⟨s,?_,?_⟩
    · rw [m,y,gather_insert,decode,union_comm]
    have h := z.end_eq
    rw [zero_add,u.tally] at h
    rw [h] at l
    rw [← u.rule.dim] at o
    simp only [recoverCost,steps,List.length_cons,List.length_nil,emitCost_eq]
    ring_nf at *
    omega

theorem Pack.joined (z : Pack h B c v d 0 U P)
    (u : Complete h B A v d P C T J G)
    (o : Order (Fin n)) : Good (TF.joined U o C J) G (c+150000000) := by
  refine ⟨rfl,fun r => ?_,z.joined_time u,z.found u o,fun _ _ _ p => z.fetch_spec u p⟩
  simp only [TF.joined,applyAll,z.fill]
  exact (u.eval r).1

end FastLDMI.Arms.TF
