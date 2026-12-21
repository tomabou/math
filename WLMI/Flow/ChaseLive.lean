import WLMI.Flow.ChaseSeen

/-! # Replaying the visible prefix, postponing the final pivots -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Chase
open Function Finset Layer Flow
open WLMI.Flag (partition untag tag)
variable {K : Type} [Field K] {n d L T : ℕ}
  {S : Pair K n (n+n)} {D : Tab K n (n+n)}
  {x y : Wt n} {p q : Wt (n+n)} {a b b₀ : Height n} {c c₀ : Height (n+n)}
  {i j u v : Fin n} {e f : Fin (n+n)} {st : Stack n (n+n)}
variable {A : Finset (Node n)} {r : List (Fin n)}
   {s : List (Tok (Node n))} {m : Mode n (n+n)} {G : Node n → List (Node n)}

variable {src : Node n → Option (Fin n)} {z : Node n}

abbrev Move (n : ℕ) := Order n (n+n) × ℕ × Mode n (n+n)
abbrev Answer (n : ℕ) := Order n (n+n) × ℕ × Stack n (n+n)

def work (S : Pair K n (n+n)) (x y : Wt n) (z : Move n) : Work K n (n+n) :=
  ((S,(x,y),z.1),z.2)

def answer (z : Move n) : Answer n :=
  (z.1,z.2.1,match z.2.2 with | none => [] | some p => p.2)

abbrev Info (n : ℕ) := (Fin (n+n) → Bool) × (Fin (n+n) → Option (Fin n))

def info (S : Pair K n (n+n)) (L : ℕ) (y : Wt n) (q : Wt (n+n)) (b : Height n)
    (c : Height (n+n)) : Info n :=
  (fun e => decide (viable L y q b c e),fun e => home S L y q b c (col e))

def rootAction (t : ℕ) (i : Fin n) (z : Move n) : Move n :=
  if t = 1 then (z.1,z.2.1,some (i,[]))
  else ((update z.1.1 i z.2.1,z.1.2),z.2.1+1,none)

def labelAction (v : Info n) (t : ℕ) (e : Fin (n+n)) (z : Move n) : Move n :=
  if v.1 e then
    match z.2.2 with
    | none => z
    | some (i,st) =>
      if t = 1 then (z.1,z.2.1,some ((v.2 e).getD i,(i,slot e,e)::st))
      else ((update z.1.1 i z.2.1,update z.1.2.1 (slot e) z.2.1,update z.1.2.2 e (z.2.1+1)),
        z.2.1+2,resumeAt st)
  else if t = 1 then z
  else ((z.1.1,z.1.2.1,update z.1.2.2 e z.2.1),z.2.1+1,z.2.2)

def act (v : Info n) (z : Move n) (a : Tok (Node n)) :=
  Sum.elim (fun i => rootAction a.1 i z) (fun e => labelAction v a.1 e z) a.2

def replay (v : Info n) (z : Move n) (s : List (Tok (Node n))) :=
  answer (s.foldl (act v) z)

inductive Trip (S : Pair K n (n+n)) (x y : Wt n) (p q : Wt (n+n)) (L T : ℕ) :
    Move n → ℕ → Answer n → Prop
  | done {a b : Height n} {c : Height (n+n)} {d : ℕ}
      (h : root L S a = none) : Trip S x y p q L T ((a,b,c),d,none) 1 ((a,b,c),d,[])
  | hit {a b : Height n} {c : Height (n+n)} {d : ℕ} {i j : Fin n} {st : Stack n (n+n)}
      {e : Fin (n+n)} (l : chooseL L S x p c i = some e) (r : chooseR L S y q b e = some j)
      (h : S.2.2 j = none) :
      Trip S x y p q L T ((a,b,c),d,some (i,st)) 1 ((a,b,c),d,(i,j,e)::st)
  | step {u v : Move n} {k : ℕ} {w : Answer n}
      (h : advance L T p q (work S x y u) = .inl (work S x y v))
      (g : inserted (work S x y u) L p q = 0)
      (tail : Trip S x y p q L T v k w) :
      Trip S x y p q L T u (k+1) w

def Follows (S : Pair K n (n+n)) (x y : Wt n) (p q : Wt (n+n)) (L T : ℕ)
    (v : Info n) (z : Move n) (s : List (Tok (Node n))) :=
  ∃ k, Trip S x y p q L T z k (replay v z s) ∧ s.length ≤ 2*k

variable {v₀ : Info n} {z₀ z₁ : Move n}

theorem Follows.step (g : advance L T p q (work S x y z₀) = .inl (work S x y z₁))
    (u : inserted (work S x y z₀) L p q = 0)
    (t : Follows S x y p q L T v₀ z₁ s) (s' : List (Tok (Node n)))
    (a : replay v₀ z₀ s' = replay v₀ z₁ s) (f : s'.length ≤ s.length + 2) :
    Follows S x y p q L T v₀ z₀ s' := by
  obtain ⟨k,tk,hk⟩ := t
  exact ⟨k+1,a.symm ▸ Trip.step g u tk,by omega⟩

theorem clock (g : Running D (partition K n) p q L T
    (work S x y ((a,b,c),d,some (i,st)))) : d < L := by
  have j := g.room
  obtain ⟨k,hi⟩ := g.ready
  have := k.height g.good hi
  dsimp only [Layer.live,work] at *; omega

theorem start_eq (h : root L S a = some i) :
    advance L T p q (work S x y ((a,b,c),d,none)) =
      .inl (work S x y ((a,b,c),d,some (i,[]))) := by simp [advance,work,h]

theorem fail_eq (l : chooseL L S x p c i = some e) (r : chooseR L S y q b e = none) :
    advance L T p q (work S x y ((a,b,c),d,some (i,st))) =
    .inl (work S x y ((a,b,update c e d),d+1,some (i,st))) := by
  simp [advance,visit,work,l,r]

theorem push_eq (l : chooseL L S x p c i = some e) (r : chooseR L S y q b e = some j)
    (h : S.2.2 j = some f) (k : locate S.1.2 f = some u) :
    advance L T p q (work S x y ((a,b,c),d,some (i,st))) =
    .inl (work S x y ((a,b,c),d,some (u,(i,j,e)::st))) := by
  simp [advance,visit,work,l,r,h,k]

theorem end_eq (l : chooseL L S x p c i = none) (h : S.1.2 i = none) :
    advance L T p q (work S x y ((a,b,c),d,some (i,[]))) =
    .inl (work S x y ((update a i d,b,c),d+1,none)) := by
  have hb : dropB S b i d = b := by funext j; simp [dropB,h]
  simp [advance,visit,work,l,hb,resumeAt]

theorem pop_eq (hv : Valid D (partition K n) S) (l : chooseL L S x p c i = none)
    (h : Matched S i (slot e) f) :
    advance L T p q (work S x y ((a,b,c),d,some (i,(u,slot e,e)::st))) =
    .inl (work S x y ((update a i d,update b (slot e) d,c),d+1,some (u,st))) := by
  simp [advance,visit,work,l,drop_eq hv h,resumeAt]
end WLMI.Chase
end

/-! # Root entry, failure at a root and return from a matched group -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Chase
open Function Finset Layer Flow
open WLMI.Flag (partition untag tag)
variable {K : Type} [Field K] {n d L T : ℕ}
  {S : Pair K n (n+n)} {D : Tab K n (n+n)}
  {x y : Wt n} {p q : Wt (n+n)} {a b b₀ : Height n} {c c₀ : Height (n+n)}
  {i j u v : Fin n} {e f : Fin (n+n)} {st : Stack n (n+n)}
variable {A : Finset (Node n)} {r : List (Fin n)}
   {s : List (Tok (Node n))} {m : Mode n (n+n)} {G : Node n → List (Node n)}

variable {src : Node n → Option (Fin n)} {z : Node n}

variable {len : ℕ}

def tickets (r : List (Fin n)) := (r.map row).map ask

structure Aligned (D : Tab K n (n+n)) (S : Pair K n (n+n)) (x y : Wt n) (p q : Wt (n+n))
    (L T : ℕ) (b₀ : Height n) (c₀ : Height (n+n)) (G : Node n → List (Node n))
    (a b : Height n) (c : Height (n+n)) (d : ℕ) (m : Mode n (n+n))
    (A : Finset (Node n)) (r : List (Fin n)) (s : List (Tok (Node n))) : Prop where
  run : Running D (partition K n) p q L T (work S x y ((a,b,c),d,m))
  part : S.2.1 = partition K n
  graph : Graph G S x y p q L b₀ c₀
  order : Roots S.1.2 L a (leader m ++ r)
  wait : ∀ i ∈ r, row i ∈ A
  seen : Seen L b₀ c₀ A b c (stackV m)
  path : Path S x p L c (home S L y q b₀ c₀) m
  trace : Trace G (goal S L y q b₀ c₀) A (tasks G (tickets r) (stackV m)) s

def Smaller (D : Tab K n (n+n)) (S : Pair K n (n+n)) (x y : Wt n) (p q : Wt (n+n))
    (L T : ℕ) (b₀ : Height n) (c₀ : Height (n+n)) (G : Node n → List (Node n)) (len : ℕ) :=
  ∀ {a b : Height n} {c : Height (n+n)} {d : ℕ} {m : Mode n (n+n)}
    {A : Finset (Node n)} {r : List (Fin n)} {s : List (Tok (Node n))},
    Aligned D S x y p q L T b₀ c₀ G a b c d m A r s → s.length < len →
    Follows S x y p q L T (info S L y q b₀ c₀) ((a,b,c),d,m) s

variable (ih : Smaller D S x y p q L T b₀ c₀ G s.length)
include ih

theorem idle (w : Aligned D S x y p q L T b₀ c₀ G a b c d none A r s) :
    Follows S x y p q L T (info S L y q b₀ c₀) ((a,b,c),d,none) s := by
  cases r with
  | nil =>
    have ht : s = [] := Trace.end_ w.trace
    subst s
    have hr : Roots S.1.2 L a [] := w.order
    exact ⟨1,.done hr.stop,by simp⟩
  | cons i r =>
    have hr : Roots S.1.2 L a (i::r) := w.order
    have f : Trace G (goal S L y q b₀ c₀) A (ask (row i)::tickets r) s := w.trace
    obtain ⟨v,rfl,_,k⟩ := f.fresh (w.wait _ List.mem_cons_self)
    have h := start_eq (T:=T) (p:=p) (q:=q) (x:=x) (y:=y) (b:=b) (c:=c) (d:=d) (hr.head)
    have r₀ : Aligned D S x y p q L T b₀ c₀ G a b c d (some (i,[])) (A.erase (row i)) r v := by
      refine ⟨(w.run.progress h).run,w.part,w.graph,hr,?_,Seen.beginRow w.seen i,
        Locked.root ((hr.mem _).mp List.mem_cons_self).1 rfl,k row_safe⟩
      intro j hj
      have hj₀ : j ≠ i := by rintro rfl; exact (List.nodup_cons.mp hr.nodup).1 hj
      exact mem_erase.mpr ⟨fun h => hj₀ (Sum.inl.inj h),w.wait _ (List.mem_cons_of_mem _ hj)⟩
    exact (ih r₀ (by simp)).step h rfl _ rfl (by simp)

theorem finish_root (w : Aligned D S x y p q L T b₀ c₀ G a b c d (some (i,[])) A r s)
    (he : S.1.2 i = none) (l : chooseL L S x p c i = none)
    (f : front G univ A (row i) = none) :
    Follows S x y p q L T (info S L y q b₀ c₀) ((a,b,c),d,some (i,[])) s := by
  have g : Trace G (goal S L y q b₀ c₀) A (tasks G (tickets r) [row i]) s := w.trace
  obtain ⟨z,rfl,k⟩ := g.exit f
  have h := end_eq (a:=a) (T:=T) (q:=q) (y:=y) (b:=b) (d:=d) l he
  have hr : Roots S.1.2 L a (i::r) := w.order
  have r₀ : Aligned D S x y p q L T b₀ c₀ G (update a i d) b c (d+1) none A r z :=
    ⟨(w.run.progress h).run,w.part,w.graph,hr.tail (clock w.run),w.wait,
      Seen.endRow (i:=i) w.seen,True.intro,k⟩
  exact (ih r₀ (by simp)).step h (by simp [inserted,work,l]) _ rfl (by simp)

theorem finish_child
    (w : Aligned D S x y p q L T b₀ c₀ G a b c d (some (i,(u,slot e,e)::st)) A r s)
    (l : chooseL L S x p c i = none) (f₀ : front G univ A (col e) = none)
    (hm : Matched S i (slot e) f) (hs : home S L y q b₀ c₀ (col e) = some i)
    (ha : chooseL L S x p c u = some e)
    (lk : Locked S x p L c (home S L y q b₀ c₀) u st) :
    Follows S x y p q L T (info S L y q b₀ c₀) ((a,b,c),d,some (i,(u,slot e,e)::st)) s := by
  have g : Trace G (goal S L y q b₀ c₀) A (tasks G (tickets r) (col e::nodes u st)) s := w.trace
  obtain ⟨z,rfl,k⟩ := g.exit f₀
  have h := pop_eq (a:=a) (S:=S) (T:=T) (q:=q) (y:=y) (b:=b) (u:=u) (st:=st) (d:=d) w.run.valid l hm
  have h₁ := (w.run.progress h).run
  have hd : d+1 < L := clock h₁
  have hn : chooseR L S y q (update b (slot e) d) e = none := by
    rw [right_eq w.part,ite_eq_right]
    simp [liveR]; omega
  have h' := fail_eq (T:=T) (d:=d+1) (a:=update a i d) (st:=st) ha hn
  have h₂ := (h₁.progress h').run
  have kl : viable L y q b₀ c₀ e := by
    by_contra he; simp [home,he] at hs
  have he := (first_some ha).1
  have hseen : Seen L b₀ c₀ A b c (col e::nodes u st) := w.seen
  have new : Aligned D S x y p q L T b₀ c₀ G (update a i d) (update b (slot e) d)
      (update c e (d+1)) (d+2) (some (u,st)) A r z := by
    refine ⟨h₂,w.part,w.graph,w.order.freeze hm.1 d,w.wait,
      hseen.pop w.part w.run.valid w.run.good hm he.2 hd,?_,k⟩
    exact lk.stays (not_stacked h₁.good h₁.ready.1 he.1) hd
  obtain ⟨m,t,tm⟩ := ih new (by simp)
  refine ⟨m+1+1,.step h (by simp [inserted,work,l]) (.step h' (by simp [inserted,work,ha,hn]) ?_),
    by rw [List.length_cons]; omega⟩
  simp only [replay,List.foldl_cons,act,leave,Sum.elim_inr,col,labelAction,info,kl,
    decide_true,ite_true,resumeAt,show ¬(2:ℕ)=1 by decide,ite_false]
  exact t
end WLMI.Chase
end

/-! # Turning an entry event into the exact transition of the blocking phase -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Chase
open Function Finset Layer Flow
open WLMI.Flag (partition untag tag)
variable {K : Type} [Field K] {n d L T : ℕ}
  {S : Pair K n (n+n)} {D : Tab K n (n+n)}
  {x y : Wt n} {p q : Wt (n+n)} {a b b₀ : Height n} {c c₀ : Height (n+n)}
  {i j u v : Fin n} {e f : Fin (n+n)} {st : Stack n (n+n)}
variable {A : Finset (Node n)} {r : List (Fin n)}
   {s : List (Tok (Node n))} {m : Mode n (n+n)} {G : Node n → List (Node n)}

variable {src : Node n → Option (Fin n)} {z : Node n}

variable {len : ℕ}

variable (ih : Smaller D S x y p q L T b₀ c₀ G s.length)
  (w : Aligned D S x y p q L T b₀ c₀ G a b c d (some (i,st)) A r s)
  (l : chooseL L S x p c i = some e)
  (ha : col e ∈ A)
include ih w l

theorem fail (bad : ¬ viable L y q b₀ c₀ e) (h : chooseR L S y q b e = none)
    {z : List (Tok (Node n))}
    (t : s = enter (col e)::z)
    (f : Trace G (goal S L y q b₀ c₀) (A.erase (col e))
      (tasks G (tickets r) (col e::nodes i st)) z) :
    Follows S x y p q L T (info S L y q b₀ c₀) ((a,b,c),d,some (i,st)) s := by
  subst s
  obtain ⟨v,rfl,hv⟩ := f.exit (no_source w.graph (by simp [home,bad]))
  have hx := fail_eq (a:=a) (d:=d) (st:=st) (T:=T) l h
  have hd := clock w.run
  have hl : Locked S x p L c (home S L y q b₀ c₀) i st := w.path
  have n := not_stacked w.run.good w.run.ready.1 (first_some l).1.1
  have g : Aligned D S x y p q L T b₀ c₀ G a b (update c e d) (d+1) (some (i,st))
      (A.erase (col e)) r v :=
    ⟨(w.run.progress hx).run,w.part,w.graph,w.order,
      fun j hj => mem_erase.mpr ⟨by simp [row,col],w.wait _ hj⟩,
      (w.seen.push e).kill hd,hl.stays n hd,hv⟩
  refine (ih g (by simp)).step hx (by simp [inserted,work,l,h]) _ ?_ (by simp)
  simp [replay,act,labelAction,info,bad,enter,leave]

theorem success (good : viable L y q b₀ c₀ e) (h : chooseR L S y q b e = some (slot e))
    (hj : S.2.2 (slot e) = none) (t : s = [enter (col e)]) :
    Follows S x y p q L T (info S L y q b₀ c₀) ((a,b,c),d,some (i,st)) s := by
  subst s
  refine ⟨1,?_,by simp⟩
  simp [replay,act,labelAction,info,good,enter,answer]
  exact .hit l h hj

theorem descend (good : viable L y q b₀ c₀ e) (h : chooseR L S y q b e = some (slot e))
    (hj : S.2.2 (slot e) = some f) {z : List (Tok (Node n))}
    (t : s = enter (col e)::z)
    (g : Trace G (goal S L y q b₀ c₀) (A.erase (col e))
      (tasks G (tickets r) (col e::nodes i st)) z) :
    Follows S x y p q L T (info S L y q b₀ c₀) ((a,b,c),d,some (i,st)) s := by
  subst s
  obtain ⟨u,hu⟩ := w.run.valid.back hj
  have hk : locate S.1.2 f = some u := locate_ok w.run.valid.ba hu
  have hh : home S L y q b₀ c₀ (col e) = some u := by simp [home,hj,good,hk]
  have hl : Locked S x p L c (home S L y q b₀ c₀) i st := w.path
  have hx := push_eq (a:=a) (d:=d) (st:=st) (T:=T) l h hj hk
  have g' : Aligned D S x y p q L T b₀ c₀ G a b c d (some (u,(i,slot e,e)::st))
      (A.erase (col e)) r z :=
    ⟨(w.run.progress hx).run,w.part,w.graph,w.order,
      fun j hj => mem_erase.mpr ⟨by simp [row,col],w.wait _ hj⟩,w.seen.push e,
      hl.push ⟨hu,hj⟩ hh l,g⟩
  refine (ih g' (by simp)).step hx (by simp [inserted,work,l,h,hj]) _ ?_ (by simp)
  simp [replay,act,labelAction,info,good,enter,hh]

theorem try_label {z₀ : Node n} {zs : List (Node n)}
    (hn : nodes i st = z₀::zs)
    (ff : front G univ A z₀ = some (ask (col e))) :
    Follows S x y p q L T (info S L y q b₀ c₀) ((a,b,c),d,some (i,st)) s := by
  have tr : Trace G (goal S L y q b₀ c₀) A (tasks G (tickets r) (nodes i st)) s := w.trace
  rw [hn] at tr
  obtain ⟨z,t,h₀,h₁⟩ := tr.step ff
  rw [← hn] at h₁
  have ea := (chosen ff).2
  have g : L ≤ c₀ e := (first_some l).1.2.trans (w.seen.fresh _ ea).le
  have va : viable L y q b₀ c₀ e ↔ liveR L y q b e := by
    simp only [viable,g,true_and,liveR,w.seen.right e ea g]
  by_cases k : viable L y q b₀ c₀ e
  · have pick : chooseR L S y q b e = some (slot e) := by
      rw [right_eq w.part,ite_eq_left (va.mp k)]
    cases he : S.2.2 (slot e) with
    | none =>
      have hnil := h₀ (col_wins.mpr ⟨k,he⟩)
      exact success ih w l k pick he (by rw [t,hnil])
    | some f => exact descend ih w l k pick he t (h₁ (by simp [he]))
  · have pick : chooseR L S y q b e = none := by rw [right_eq w.part,ite_eq_right (mt va.mpr k)]
    exact fail ih w l k pick t (h₁ (by simp [k]))

omit l in
theorem active :
    Follows S x y p q L T (info S L y q b₀ c₀) ((a,b,c),d,some (i,st)) s := by
  have k : Locked S x p L c (home S L y q b₀ c₀) i st := w.path
  obtain ⟨z,zs,hn,hz⟩ := k.top
  have f := Seen.pick (i:=i) (st:=st) w.seen w.run.good w.run.ready.1 w.graph hz
  dsimp only [work] at f
  cases l : chooseL L S x p c i with
  | some e => exact try_label ih w l hn (by rw [f,l]; rfl)
  | none =>
    rw [l,Option.map_none] at f
    cases k with
    | root h _ =>
      rw [nodes] at hn
      rw [← (List.cons.inj hn).1] at f
      exact finish_root ih w h l f
    | push hm hs ha lk =>
      rw [nodes] at hn
      rw [← (List.cons.inj hn).1] at f
      exact finish_child ih w l f hm hs ha lk

end WLMI.Chase
end

/-! # Exact simulation of the blocking phase until its next success or stop -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Chase
open Function Finset Layer Flow
open WLMI.Flag (partition untag tag)
variable {K : Type} [Field K] {n d L T : ℕ}
  {S : Pair K n (n+n)} {D : Tab K n (n+n)}
  {x y : Wt n} {p q : Wt (n+n)} {a b b₀ : Height n} {c c₀ : Height (n+n)}
  {i j u v : Fin n} {e f : Fin (n+n)} {st : Stack n (n+n)}
variable {A : Finset (Node n)} {r : List (Fin n)}
   {s : List (Tok (Node n))} {m : Mode n (n+n)} {G : Node n → List (Node n)}

variable {src : Node n → Option (Fin n)} {z : Node n}

variable {len : ℕ}

theorem Aligned.follows (w : Aligned D S x y p q L T b₀ c₀ G a b c d m A r s) :
    Follows S x y p q L T (info S L y q b₀ c₀) ((a,b,c),d,m) s := by
  induction s using (measure (fun l : List (Tok (Node n)) => l.length)).wf.induction
      generalizing a b c d m A r with
  | h s ih =>
    have sm : Smaller D S x y p q L T b₀ c₀ G s.length :=
      fun {_ _ _ _ _ _ _ s'} h hs => ih s' hs h
    rcases m with _|⟨i,st⟩
    · exact idle sm w
    · exact active sm w

theorem correct (g : Graph G S x y p q L b c) (r₀ : Roots S.1.2 L a r)
    (hr : Running D (partition K n) p q L T (work S x y ((a,b,c),d,none)))
    (hs : S.2.1 = partition K n) (tr : Sources G (goal S L y q b c) (r.map row) s) :
    Follows S x y p q L T (info S L y q b c) ((a,b,c),d,none) s :=
  Aligned.follows (G:=G) (D:=D) (r:=r) (A:=univ)
    ⟨hr,hs,g,r₀,fun _ _ => mem_univ _,Seen.start ..,True.intro,tr⟩

end WLMI.Chase
end

/-! # Costed replay on three balanced trees -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Chase
open Function Layer Flow Model Model.Build
open WLMI.Flag (partition untag tag)
variable {K X Y : Type} [Field K] [DecidableEq K] {n d L T h t a b k : ℕ}

def setCode {m : ℕ} (P : Buffer.Store K Y m t a) {f : X → P.Data}
    {g : X → Fin m} {v : X → Y} {u : ℕ} (r : Build K f b) (s : Build K g k) (q : Build K v u) :
    Build K (fun x => P.set (f x) (g x) (v x)) (b+(k+u+1)+1+a) :=
  (r.pair (s.pair q)).seq P.change

variable (R : Buffer.Store K ℕ n (100*(h+1)*n) (100*(h+1)))
    (C : Buffer.Store K ℕ (n+n) (100*(h+1)*(n+n)) (100*(h+1)))

namespace Live
abbrev State := (R.Data × R.Data × C.Data) × ℕ × Mode n (n+n)

def encode (z : Move n) : State R C :=
  ((R.load z.1.1,R.load z.1.2.1,C.load z.1.2.2),z.2)

def decode (w : State R C) : Answer n :=
  ((R.get w.1.1,R.get w.1.2.1,C.get w.1.2.2),w.2.1,
    match w.2.2 with | none => [] | Option.some p => p.2)

def rt (t : ℕ) (i : Fin n) (z : State R C) : State R C :=
  if t = 1 then (z.1,z.2.1,Option.some (i,[]))
  else ((R.set z.1.1 i z.2.1,z.1.2),z.2.1+1,none)

def atTop (v : Info n) (t : ℕ) (e : Fin (n+n)) (z : State R C) (a : Fin n × Stack n (n+n)) :
    State R C :=
  if t = 1 then (z.1,z.2.1,Option.some ((v.2 e).getD a.1,(a.1,slot e,e)::a.2))
  else ((R.set z.1.1 a.1 z.2.1,R.set z.1.2.1 (slot e) z.2.1,C.set z.1.2.2 e (z.2.1+1)),
    z.2.1+2,resumeAt a.2)

def lb (v : Info n) (t : ℕ) (e : Fin (n+n)) (z : State R C) : State R C :=
  if v.1 e then
    match z.2.2 with
    | none => z
    | Option.some p => atTop R C v t e z p
  else if t = 1 then z
  else ((z.1.1,z.1.2.1,C.set z.1.2.2 e z.2.1),z.2.1+1,z.2.2)

def updateOne (z : Info n × State R C) (a : Tok (Node n)) :=
  (z.1, Sum.elim (fun i => rt R C a.1 i z.2) (fun e => lb R C z.1 a.1 e z.2) a.2)

theorem decode_ok (z : Move n) : decode R C (encode R C z) = answer z := by
  simp only [decode,encode,answer,R.read_all,C.read_all]

theorem update_ok (v : Info n) (z : Move n) (a : Tok (Node n)) :
    updateOne R C (v,encode R C z) a = (v,encode R C (act v z a)) := by
  rcases a with ⟨t,i|e⟩
  · by_cases h : t = 1 <;> simp [updateOne,act,rt,rootAction,encode,h,R.write]
  · rcases z with ⟨o,d,_|⟨i,st⟩⟩ <;> cases he : v.1 e <;> by_cases h : t = 1 <;>
      simp [updateOne,act,lb,atTop,labelAction,encode,he,h,R.write,C.write]

theorem fold_ok (v : Info n) (z : Move n) (s : List (Tok (Node n))) :
    s.foldl (updateOne R C) (v,encode R C z) = (v,encode R C (s.foldl (act v) z)) := by
  induction s generalizing z with
  | nil => rfl
  | cons a s ih => rw [List.foldl_cons,List.foldl_cons,update_ok,ih]

def encodeCode : Build K (encode R C) (500*(n+1)*(h+1)) := by
  apply Build.limit
  · exact pair (pair ((atom .fst).proj₁.seq R.make)
      (pair ((atom .fst).proj₂.proj₁.seq R.make) ((atom .fst).proj₂.proj₂.seq C.make))) (atom .snd)
  · ring_nf; omega

def decodeCode : Build K (decode R C) (500*(n+1)*(h+1)) := by
  apply Build.limit
  · unfold decode
    apply pair (pair ((atom .fst).proj₁.seq R.unload)
      (pair ((atom .fst).proj₂.proj₁.seq R.unload) ((atom .fst).proj₂.proj₂.seq C.unload)))
    apply pair (atom .snd).proj₁
    refine' (casesO (K:=K) (p:=fun z : State R C => z.2.2) (f:=fun _ => []) (g:=fun _ a => a.2)
      (atom .snd).proj₂ (atom .emptyList) (atom .snd).proj₂).equal _
    intro z; cases z.2.2 <;> rfl
  · ring_nf; omega

abbrev In := (Info n × State R C) × Tok (Node n)
abbrev Arg := In R C × Fin (n+n)

def topCode : Build K (fun z : Arg R C × Fin n × Stack n (n+n) =>
    atTop R C z.1.1.1.1 z.1.1.2.1 z.1.2 z.1.1.1.2 z.2) (1000*(h+1)) := by
  apply Build.limit
  · unfold atTop slot
    apply Build.cond
    · chrom
    · apply pair
      · scalar
      · apply pair
        · scalar
        · apply Build.some
          apply pair
          · scalar
          · apply push <;> chrom
    · apply pair
      · apply pair
        · apply setCode R <;> chrom
        · apply pair
          · apply setCode R <;> chrom
          · apply setCode C <;> chrom
      · apply pair
        · apply nadd _ (natural 2); scalar
        · exact (atom .snd).proj₂.seq resumeCode
  · omega

end Live
end WLMI.Chase
end
