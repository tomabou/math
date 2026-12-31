import NR53.ClusterKey
import NR53.Duel
import NR53.LadderAsk

/-! An order is represented by the physical indices in increasing
order. This identifies scalar minimum scans with first live elements. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ladder
open UMP.Root UMP.Root.UnitStep UMP.Root.UnitStep.Stack
variable {F R J T S : Type} [Field F] [DecidableEq F]
  {X : Type} {I : Type*} {U : I → ℝ}

section
open Buffered.Duel

def Interval (loc : R → ℕ) (k : ℕ) (xs : List R) : Prop :=
  ∀ i (h : i < xs.length), loc xs[i] = k+i

structure Listing (loc : R → ℕ) (xs : List R) : Prop where
  covers : ∀ i, i ∈ xs
  order : Interval loc 0 xs

variable {loc : R → ℕ} {xs : List R} {k : ℕ} {i : R}

theorem Interval.head (u : Interval loc k (i::xs)) : loc i = k := by
  exact u 0 (by simp)

theorem Interval.tail (u : Interval loc k (i::xs)) : Interval loc (k+1) xs := by
  intro t h
  have w := u (t+1) (by simp [h])
  simpa [Nat.add_assoc,Nat.add_comm 1] using w

theorem Listing.addr (u : Listing loc xs) (j : ℕ) (h : j < xs.length) :
    loc xs[j] = j := by simpa using u.order j h

theorem Listing.pos (u : Listing loc xs) (i : R) :
    ∃ h : loc i < xs.length, xs[loc i] = i := by
  obtain ⟨j,h,rfl⟩ := List.mem_iff_getElem.mp (u.covers i)
  exact ⟨by rw [u.addr j h];exact h,by simp [u.addr j h]⟩

theorem Listing.lt (u : Listing loc xs) (i : R) : loc i < xs.length := (u.pos i).choose

theorem Listing.inj (u : Listing loc xs) : Function.Injective loc := by
  intro i j e
  have a := (u.pos i).choose_spec
  have b := (u.pos j).choose_spec
  simp only [e] at a
  exact a.symm.trans b

theorem Listing.count [Fintype R] (u : Listing loc xs) : Fintype.card R = xs.length := by
  let e : R ≃ Fin xs.length :=
    ⟨fun i => ⟨loc i,u.lt i⟩,fun j => xs[j.val],fun i => (u.pos i).choose_spec,
      fun j => Fin.ext (u.addr j.val j.isLt)⟩
  exact (Fintype.card_congr e).trans (Fintype.card_fin _)

def slot (loc : R → ℕ) (n : ℕ) : Option R → ℕ
  | none => n
  | some i => loc i

theorem Listing.first (u : Listing loc xs) {p : R → Bool} {f : ℕ → Bool}
    (matchAt : ∀ j, f (loc j) = p j) :
    seek xs.length f = slot loc xs.length (xs.find? p) := by
  have bound : seek xs.length f ≤ xs.length :=
    ((least_iff _ _ _ _).mp (le_refl (seek xs.length f))).1
  cases hit : xs.find? p with
  | none =>
    apply le_antisymm bound
    refine (least_iff _ _ _ _).mpr ⟨le_rfl,fun j hj => ?_⟩
    have w := List.find?_eq_none.mp hit xs[j] (u.covers _)
    rw [← matchAt,u.addr _ hj] at w
    simp [w]
  | some v =>
    obtain ⟨yes,j,hj,rfl,prev⟩ := List.find?_eq_some_iff_getElem.mp hit
    rw [slot,u.addr j hj]
    rw [← matchAt,u.addr _ hj] at yes
    have e := ((least_iff _ _ _ _).mp (le_refl (seek xs.length f))).2 j hj
    refine le_antisymm (by simpa [yes] using e) ?_
    refine (least_iff _ _ _ _).mpr ⟨hj.le,fun i hi => ?_⟩
    by_cases l : i < j
    · have z := prev i l
      rw [← matchAt,u.addr i hi] at z
      cases g : f i <;> simp [g,hj.le] at z ⊢
    · split <;> omega

end

/-! Indices encode choices and color names. Success records a pair
at each participating level. All lower answers survive a store above them. -/
section

def Agree {Y : Type} (k : ℕ) (a b : Mem Y) : Prop := ∀ i < k, a i = b i

def lift {Y : Type} (k : ℕ) (f : Mem Y) (y : Y) : Mem Y := store f k y

theorem Agree.lifted {Y : Type} {k : ℕ} {a b : Mem Y} {x y : Y}
    (u : Agree k a b) (w : x = y) : Agree (k+1) (store a k x) (lift k b y) := by
  intro i hi
  unfold lift
  by_cases z : i = k
  · subst i;simp [w]
  · rw [store_other _ _ z,store_other _ _ z];exact u i (by omega)

def Written (loc : R → ℕ) (m : Mem ℕ) (c : R → R) : Prop :=
  ∀ i, m (loc i) = loc (c i)

def MarksOK (k : ℕ) (loc : R → ℕ) (prev : Marks → S → Prop)
    (m : Marks) (s : Registry R S) : Prop := Written loc (m k) s.1 ∧ prev m s.2

def Stable (k : ℕ) (prev : Marks → S → Prop) : Prop :=
  ∀ m s, prev m s → ∀ j, k ≤ j → ∀ c, prev (store m j c) s

def trail (k : ℕ) (loc : R → ℕ) (path : T → Picks) (t : Path R T) : Picks :=
  lift k (path t.2) (loc t.1.1,loc t.1.2)

structure Echo (k : ℕ) (prev : Marks → S → Prop) (path : T → Picks)
    (v : Reply) (b : Stack.Answer S T) : Prop where
  state : prev v.2.1 b.state
  flag : v.1 = b.out.isSome
  pathAt : ∀ t, b.out = some t → Agree k v.2.2 (path t)

variable {k : ℕ} {prev : Marks → S → Prop} {loc : R → ℕ} {path : T → Picks}

theorem Stable.next (h : Stable k prev) (loc : R → ℕ) :
    Stable (k+1) (MarksOK k loc prev) := by
  intro m s u j d c
  refine ⟨?_,h m s.2 u.2 j (by omega) c⟩
  rw [store_other _ _ (show k ≠ j by omega)]
  exact u.1

theorem attach {z : Paint} {n : ℕ} {color : R → R} {r : Reply} {s : S}
    (h : Stable k prev) (l : ∀ i, loc i < n)
    (u : Written loc (key z) color) (v : prev r.2.1 s) :
    MarksOK k loc prev (close k n z r).2.1 (color,s) := by
  refine ⟨?_,h _ _ v k le_rfl _⟩
  intro i
  simp [close,l i,u i]

theorem Written.beginPaint {c : R → R} {m : Mem ℕ} (h : Written loc m c) (i : ℕ) :
    Written loc (key (Ladder.beginPaint m i)) c :=
  fun j => (key_begins _ _ _).trans (h j)

theorem Written.joinPaint [DecidableEq R] {c : R → R} {z : Paint}
    {i j a : R} (h : Written loc (key z) c) (u : Inks z (loc a))
    (inj : Function.Injective loc) (hit : c i = c a ∨ c j = c a) :
    Written loc (key (Ladder.joinPaint z (loc i) (loc j))) (combine c i j) := by
  have e : key z (loc i) = key z (loc a) ∨ key z (loc j) = key z (loc a) := by
    simpa only [h _,inj.eq_iff] using hit
  intro b
  rw [u.join_key e]
  simp only [h _,inj.eq_iff,combine]
  split <;> rfl

end

/-! A view of the actual child loop with immutable parameters factored
out. Unused iterations call only disabled children. -/
section

abbrev query (k : ℕ) (x : Request F) := (routine F).visit k x

def roll (k : ℕ) (p : Params F) : ℕ → Walk → Walk × ℕ
  | 0, w => (w,0)
  | n+1, w =>
    let b := query k (child (p,w))
    let u := roll k p n (respond p w b.1)
    (u.1,b.2+1+u.2)

theorem follow (k : ℕ) (p : Params F) (n : ℕ) (w : Walk) :
    (routine F).follow (query k) n (p,w) =
      ((p,(roll k p n w).1),(roll k p n w).2) := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    rw [FanFold.follow,roll]
    change (let b := query k (child (p,w))
            let u := (routine F).follow (query k) n (p,respond p w b.1)
            (u.1,b.2+1+u.2)) = _
    dsimp only
    rw [ih]

theorem visit (k : ℕ) (x : Request F) :
    query (k+1) x =
      let e := enter x k
      let p := e.2.1
      let w := roll k p e.1 e.2.2
      (close p.2.1 p.1.1.1.1 w.1.2.1 w.1.2.2,
        1+fare x k+w.2+(p.1.1.1.1+1)) := by
  unfold query
  rw [FanFold.visit]
  dsimp only
  rw [show (routine F).enter (x,k) = enter x k from rfl]
  generalize enter x k = a
  obtain ⟨_,p,w⟩ := a
  rw [follow k p _ w]
  rfl

theorem disabled {x : Request F} (h : x.1.1 = false) (k : ℕ) :
    (query k x).2 ≤ 3 := by
  cases k with
  | zero => exact (by change 1 ≤ 3;omega)
  | succ k => simp [visit,enter,h,prepare,roll,fare]

variable {p : Params F} {w : Walk} {k n : ℕ}

theorem offline (h : enabled p w = false) (k : ℕ) :
    (query k (child (p,w))).2 ≤ 3 := disabled h k

theorem finish (h : w.1.2 = 0 ∨ p.1.1.1.1 ≤ w.1.1) :
    (roll k p n w).1.2 = w.2 ∧ (roll k p n w).2 ≤ 4*n := by
  induction n generalizing w with
  | zero => simp [roll]
  | succ n ih =>
    have t : want p w = false := by
      rcases h with l|l
      · simp [want,l]
      · simp [want,l.not_gt]
    have b : enabled p w = false := by simp [enabled,t]
    have c := offline b k
    have v := ih (w := ((w.1.1+1,w.1.2),w.2))
      (by dsimp only;omega)
    rw [roll]
    simp only [respond,b,t,Bool.false_eq_true,↓reduceIte]
    exact ⟨v.1,by omega⟩

def account (p : Params F) (out : Walk × ℕ) : Reply :=
  close p.2.1 p.1.1.1.1 out.1.2.1 out.1.2.2

theorem at_finish (h : w.1.2 = 0 ∨ p.1.1.1.1 ≤ w.1.1) :
    account p (roll k p n w) = close p.2.1 p.1.1.1.1 w.2.1 w.2.2 := by
  unfold account
  rw [(finish h).1]

end

/-! The local alpha, beta and gamma tests implement the ordered
candidate from the reference stack. Every descent is to two active rows. -/
section
open UMP.Root.Cursor
variable [DecidableEq R] {loc : R → ℕ} {q : Engine R S T}
  {a i e f : R} {c d : R → F} {g : Option R} {v : Rays F}
  {k j b n m : ℕ} {sh : Shelf F} {z : Paint} {book : Book} {color : R → R}

section

structure Matches (v : Rays F) (loc : R → ℕ) (q : Engine R S T) (c d : R → F) : Prop where
  inj : Function.Injective loc
  bound : ∀ i, loc i < v.1.1
  active : ∀ i, v.1.2 (loc i) = q.active i
  left : ∀ i, v.2.1 (loc i) = c i
  right : ∀ i, v.2.2 (loc i) = d i

def params (k : ℕ) (sh : Shelf F) (v : Rays F) (loc : R → ℕ)
    (a : R) (g : Option R) : Params F :=
  ((v,loc a,slot loc v.1.1 g),k,sh)

def atRow (j m : ℕ) (z : Paint) (book : Book) : Walk := ((j,m),z,false,book)

omit [DecidableEq R] in
theorem Matches.entry (h : Matches v loc q c d) (i : R) :
    incident v (loc i) = true ↔ q.active i = true ∧ Incident c d i := by
  simp [incident,h.left,h.right,h.active,Incident]

omit [DecidableEq R] in
theorem Matches.diff (h : Matches v loc q c d) (a i : R) :
    cross v (loc a) (loc i) = true ↔ Cross c d a i := by
  simp [cross,h.left,h.right,sub_eq_zero,Cross]

theorem Matches.test (h : Matches v loc q c d) (u : Written loc (key z) color) :
    want (params k sh v loc a g) (atRow (loc i) (m+1) z book) = true ↔
      q.active i = true ∧ beta c d a color i = true := by
  simp [params,atRow,want,h.bound,h.entry,u i,u a,h.inj.eq_iff,beta,and_assoc]

theorem Matches.none (h : Matches v loc q c d)
    (no : choose c d color a (some i) g = none) :
    enabled (params k sh v loc a g) (atRow (loc i) (m+1) z book) = false := by
  have ne : ¬Cross c d a i := by intro e;simp [choose,e] at no
  cases g with
  | none =>
    have ce : cross v (loc a) (loc i) = false := Bool.eq_false_iff.mpr (mt (h.diff a i).mp ne)
    simp [enabled,params,atRow,slot,ce]
  | some y =>
    simp only [choose,ne,↓reduceIte] at no
    split at no <;> contradiction

def Selected (q : Engine R S T) (loc : R → ℕ) (color : R → R) (a e f : R)
    (p : Params F) (w : Walk) : Prop :=
  enabled p w = true ∧ pairAt p w = (loc e,loc f) ∧ q.active e = true ∧
    q.active f = true ∧ (color e = color a ∨ color f = color a)

theorem Matches.some (h : Matches v loc q c d) (u : Written loc (key z) color)
    (ha : q.active a = true) (hg : ∀ t, g = some t → q.active t = true)
    (hi : q.active i = true) (hw : beta c d a color i = true)
    (yes : choose c d color a (some i) g = some (e,f)) :
    Selected q loc color a e f (params k sh v loc a g) (atRow (loc i) (m+1) z book) := by
  have t := (h.test (k := k) (sh := sh) (g := g) (m := m) (book := book) u).mpr ⟨hi,hw⟩
  by_cases ac : Cross c d a i
  · simp only [choose] at yes
    rw [ite_eq_left ac,Option.some.injEq,Prod.mk.injEq] at yes
    obtain ⟨rfl,rfl⟩ := yes
    simp only [Selected,enabled,t,pairAt]
    simp [params,atRow,(h.diff a i).mpr ac,choosePair,ha,hi]
  cases g with
  | none => simp [choose,ac] at yes
  | some l =>
    have hl := hg l rfl
    by_cases cl : color a = color l
    · simp [choose,ac,cl] at yes
      obtain ⟨rfl,rfl⟩ := yes
      simp only [Selected,enabled,t,pairAt]
      simp [params,atRow,slot,h.diff,ac,choosePair,hi,hl,h.bound,u a,u l,cl]
    · simp [choose,ac,cl] at yes
      obtain ⟨rfl,rfl⟩ := yes
      simp only [Selected,enabled,t,pairAt]
      simp [params,atRow,slot,h.diff,ac,choosePair,ha,hl,h.bound,u a,u l,h.inj.eq_iff,cl]

end

/-! Equations for the reference climb, indexed by a suffix of the
full order. A rejected or inactive row consumes no child visits. -/
section
variable {s : S} {tail : List R} {t : T}

def charge (m : ℕ) (x : Stack.Answer S T) : Stack.Answer S T :=
  ⟨x.state,x.out,m+x.visits⟩

def retry (q : Engine R S T) (c d : R → F) (a : R) (g : Option R)
    (m : ℕ) (color : R → R) (s : S) (tail : List R) :=
  climb q c d a g m color s (tail.filter q.active)

theorem retry_skip (g : Option R) (m : ℕ) (s : S) (tail : List R)
    (no : ¬(q.active i = true ∧ beta c d a color i = true)) :
    ∃ t, retry q c d a g (m+1) color s (i::tail) =
      charge t (retry q c d a g (m+1) color s tail) := by
  cases hi : q.active i with
  | false =>
    refine ⟨0,?_⟩
    simp [retry,hi,charge]
  | true =>
    have hn : ¬ beta c d a color i = true := fun hb => no ⟨hi,hb⟩
    refine ⟨1,?_⟩
    unfold retry
    rw [climb,climb]
    simp only [List.filter_cons,hi,↓reduceIte,seek,hn,Bool.false_eq_true,charge]
    split
    · simp [Nat.add_comm]
    · split <;> simp [Nat.add_assoc,Nat.add_comm]

theorem retry_stop (m : ℕ) (s : S) (tail : List R)
    (hi : q.active i = true) (hb : beta c d a color i = true)
    (no : choose c d color a (some i) g = none) :
    retry q c d a g (m+1) color s (i::tail) = ⟨(color,s),none,1⟩ := by
  simp [retry,climb,hi,seek,hb,no]

theorem retry_more (m : ℕ) (tail : List R)
    (hi : q.active i = true) (hb : beta c d a color i = true)
    (yes : choose c d color a (some i) g = some (e,f))
    (miss : (q.ask e f s).out = none) :
    retry q c d a g (m+1) color s (i::tail) =
      charge (1+(q.ask e f s).visits) (retry q c d a g m (combine color e f)
        (q.ask e f s).state (i::tail)) := by
  simp [retry,climb,hi,seek,hb,yes,miss,charge]

theorem retry_hit (m : ℕ) (tail : List R)
    (hi : q.active i = true) (hb : beta c d a color i = true)
    (yes : choose c d color a (some i) g = some (e,f))
    (win : (q.ask e f s).out = some t) :
    retry q c d a g (m+1) color s (i::tail) =
      ⟨(color,(q.ask e f s).state),some ((e,f),t),1+(q.ask e f s).visits⟩ := by
  simp [retry,climb,hi,seek,hb,yes,win]

end

end

end NR53.Ladder
