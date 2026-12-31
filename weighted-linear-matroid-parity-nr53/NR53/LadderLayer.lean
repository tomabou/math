import NR53.LadderReply
import NR53.LadderAsk
import NR53.DuelPrice

/-! Accounting for failed, unused and successful calls. The coefficient
on recursive visits stays the same at every level. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ladder
open UMP.Root UMP.Root.UnitStep UMP.Root.UnitStep.Stack
variable {F R J T S : Type} [Field F] [DecidableEq F]
  {X : Type} {I : Type*} {U : I → ℝ}

section
open UMP.Root.Cursor

section
variable {loc : R → ℕ} {q : Engine R S T}
  {a i e f : R} {c d : R → F} {g : Option R} {v : Rays F}
  {k j b n m : ℕ} {sh : Shelf F} {z : Paint} {book : Book} {color : R → R}
variable {prev : Marks → S → Prop} {path : T → Picks} {p : Params F} {w w' : Walk}
  {s : S} {tail : List R} {rate : ℕ}

def ask (k : ℕ) (sh : Shelf F) (i j : ℕ) (book : Book) :=
  query k ((true,i,j),sh,book)

def Serves (k : ℕ) (sh : Shelf F) (loc : R → ℕ) (q : Engine R S T)
    (prev : Marks → S → Prop) (path : T → Picks) (rate : ℕ) : Prop :=
  ∀ (i j : R) (book : Book) (s : S), q.active i = true → q.active j = true →
    prev book.1 s →
    let r := ask k sh (loc i) (loc j) book
    Echo k prev path r.1 (q.ask i j s) ∧ r.2 ≤ rate * (q.ask i j s).visits

def Sim (k : ℕ) (loc : R → ℕ) (prev : Marks → S → Prop) (path : T → Picks)
    (rate : ℕ) (p : Params F) (n : ℕ) (w : Walk)
    (b : Stack.Answer (Registry R S) (Path R T)) : Prop :=
  Echo (k+1) (MarksOK k loc prev) (trail k loc path) (account p (roll k p n w)) b ∧
    (roll k p n w).2 ≤ 4*n+rate*b.visits

variable {ans : Stack.Answer (Registry R S) (Path R T)}

theorem Sim.before (r : Reply × ℕ) (fee : ℕ) (eq : query k (child (p,w)) = r)
    (update : respond p w r.1 = w') (cost : r.2 ≤ 3+rate*fee)
    (h : Sim k loc prev path rate p n w' ans) :
    Sim k loc prev path rate p (n+1) w (charge fee ans) := by
  unfold Sim
  rw [roll]
  dsimp only
  rw [eq,update]
  refine ⟨⟨h.1.state,h.1.flag,h.1.pathAt⟩,?_⟩
  have l := h.2
  simp only [charge,Nat.mul_add]
  omega

theorem Sim.no (st : Stable k prev) (tag : p.2.1 = k) (l : ∀ i, loc i < p.1.1.1.1)
    (stop : w.1.2 = 0 ∨ p.1.1.1.1 ≤ w.1.1) (flag : w.2.2.1 = false)
    (u : Written loc (key w.2.1) color) (v : prev w.2.2.2.1 s) (m : ℕ) :
    Sim k loc prev path rate p n w ⟨(color,s),none,m⟩ := by
  refine ⟨?_,(finish stop).2.trans (Nat.le_add_right _ _)⟩
  rw [at_finish stop,tag]
  exact ⟨attach st l u v,flag,fun t e => by contradiction⟩

theorem Sim.yes {t : T} {r : Reply} (st : Stable k prev)
    (tag : p.2.1 = k) (l : ∀ i, loc i < p.1.1.1.1)
    (u : Written loc (key z) color) (v : Echo k prev path r (q.ask e f s))
    (ht : (q.ask e f s).out = some t) (m : ℕ) :
    Sim k loc prev path rate p n ((j,0),z,true,save k (loc e,loc f) r.2)
      ⟨(color,(q.ask e f s).state),some ((e,f),t),m⟩ := by
  have z0 : (((j,0),z,true,save k (loc e,loc f) r.2) : Walk).1.2 = 0 := rfl
  refine ⟨?_,(finish (.inl z0)).2.trans (Nat.le_add_right _ _)⟩
  rw [at_finish (.inl z0),tag]
  refine ⟨attach st l u v.state,rfl,?_⟩
  intro t' he
  cases he
  exact (v.pathAt _ ht).lifted rfl

end

/-! Simulation of every suffix of the recursive beta scan. Work on
a failed descent is retained in both the returned registry and the bound. -/
section
variable [DecidableEq R] {loc : R → ℕ} {q : Engine R S T}
  {a i e f : R} {c d : R → F} {g : Option R} {v : Rays F}
  {k j b n m : ℕ} {sh : Shelf F} {z : Paint} {book : Book} {color : R → R}

section
variable {prev : Marks → S → Prop} {path : T → Picks} {p : Params F} {w w' : Walk}
  {s : S} {tail : List R} {rate : ℕ}

set_option maxHeartbeats 700000 in
theorem simulate (st : Stable k prev) (sv : Serves k sh loc q prev path rate)
    (dsc : Matches v loc q c d)
    (ha : q.active a = true) (hg : ∀ r, g = some r → q.active r = true)
    (u : Written loc (key z) color) (h : Inks z (loc a)) (hs : prev book.1 s)
    (list : Interval loc j tail) (endAt : j + tail.length = v.1.1)
    (enough : m + tail.length ≤ n) :
    Sim k loc prev path rate (params k sh v loc a g) n (atRow j m z book)
      (retry q c d a g m color s tail) := by
  induction n generalizing j m tail z book color s with
  | zero =>
    have hm : m = 0 := by omega
    subst m
    rw [retry,climb]
    exact Sim.no st rfl dsc.bound (.inl rfl) rfl u hs _
  | succ n ih =>
    cases m with
    | zero =>
      rw [retry,climb]
      exact Sim.no st rfl dsc.bound (.inl rfl) rfl u hs _
    | succ m =>
      cases tail with
      | nil =>
        have last : v.1.1 ≤ j := by simpa using endAt.ge
        simp only [retry,List.filter_nil,climb,seek,List.head?_nil,choose]
        exact Sim.no st rfl dsc.bound (.inr last) rfl u hs _
      | cons i tail =>
        have he := list.head
        subst j
        let p := params k sh v loc a g
        let w := atRow (loc i) (m+1) z book
        have test : want p w = true ↔ _ := dsc.test u
        simp only [List.length_cons] at enough endAt
        by_cases ok : q.active i = true ∧ beta c d a color i = true
        · obtain ⟨hi,hb⟩ := ok
          have hw := test.mpr ⟨hi,hb⟩
          cases hy : choose c d color a (some i) g with
          | none =>
            have en : enabled p w = false := dsc.none hy
            rw [retry_stop m s tail hi hb hy]
            apply Sim.before (ans := ⟨(color,s),none,1⟩) (query k (child (p,w))) 0 rfl
              (w' := atRow (loc i) 0 z book)
            · simp only [respond,en,hw,↓reduceIte,Bool.false_eq_true]
              rfl
            · simpa using offline en k
            · exact Sim.no st rfl dsc.bound (.inl rfl) rfl u hs _
          | some pr =>
            obtain ⟨e,f⟩ := pr
            have chosen : Selected q loc color a e f p w := dsc.some u ha hg hi hb hy
            obtain ⟨en,xy,ce,cf,meets⟩ := chosen
            let r := ask k sh (loc e) (loc f) book
            have call : query k (child (p,w)) = r := by
              simp only [child,en,xy]
              rfl
            obtain ⟨resp,le⟩ := sv e f book s ce cf hs
            have cost : r.2 ≤ 3+rate*(1+(q.ask e f s).visits) := by
              rw [Nat.mul_add]
              exact le.trans (by omega)
            have flag : r.1.1 = (q.ask e f s).out.isSome := resp.flag
            cases hit : (q.ask e f s).out with
            | none =>
              rw [retry_more m _ hi hb hy hit]
              let z' := joinPaint z (loc e) (loc f)
              apply Sim.before r _ call (w' := atRow (loc i) m z' r.1.2) _ cost
              · exact ih (u.joinPaint h dsc.inj meets) (h.join _ _) resp.state list
                  (by simpa using endAt) (by simp only [List.length_cons];omega)
              · simp only [respond,en,xy,flag,hit,Option.isSome_none,↓reduceIte,Bool.false_eq_true]
                rfl
            | some t =>
              rw [retry_hit m _ hi hb hy hit]
              let w' : Walk := ((loc i,0),z,true,save k (loc e,loc f) r.1.2)
              apply Sim.before r (1+(q.ask e f s).visits) call (w' := w')
                (ans := ⟨(color,(q.ask e f s).state),some ((e,f),t),0⟩) _ cost
              · exact Sim.yes st rfl dsc.bound u resp hit 0
              · simp only [respond,en,xy,flag,hit,Option.isSome_some,↓reduceIte]
                rfl
        · obtain ⟨fee,eq⟩ := retry_skip g m s tail ok
          have no := Bool.eq_false_iff.mpr (mt test.mp ok)
          have en : enabled p w = false := by simp [enabled,no]
          rw [eq]
          apply Sim.before (query k (child (p,w))) fee rfl
            (w' := atRow (loc i+1) (m+1) z book)
          · simp only [respond,en,no,Bool.false_eq_true,↓reduceIte]
            rfl
          · exact (offline en k).trans (Nat.le_add_right _ _)
          · exact ih u h hs list.tail (by omega) (by omega)

end

/-! Identifying each of the two permanent cursors in a comparison
with an actual scan of the queried numerical columns. -/
section
variable {xs : List R}

def alpha (q : Engine R S T) (xs : List R) (c d : R → F) :=
  seek (fun i => decide (Incident c d i)) (xs.filter q.active)

def gamma (q : Engine R S T) (xs : List R) (c d : R → F) (a : R) :=
  seek (fun i => decide (Cross c d a i)) (xs.filter q.active)

omit [DecidableEq R] in
theorem Matches.first (h : Matches v loc q c d) (l : Listing loc xs)
    (size : v.1.1 = xs.length) :
    Ladder.first v = slot loc xs.length (alpha q xs c d).rest.head? := by
  rw [Ladder.first,alpha,seek_first,List.find?_filter,size]
  apply l.first
  intro i
  exact Bool.eq_iff_iff.mpr (by simp [h.entry])

omit [DecidableEq R] in
theorem Matches.third (h : Matches v loc q c d) (l : Listing loc xs)
    (size : v.1.1 = xs.length) (e : Ladder.first v = loc a) :
    Ladder.third v = slot loc xs.length (gamma q xs c d a).rest.head? := by
  rw [Ladder.third,gamma,seek_first,List.find?_filter,size,e]
  apply l.first
  intro i
  exact Bool.eq_iff_iff.mpr (by simp [h.active,h.diff])

omit [DecidableEq R] in
theorem seek_active {p : R → Bool} (h : (seek p (xs.filter q.active)).rest.head? = some a) :
    q.active a = true := by
  rw [seek_first] at h
  exact (List.mem_filter.mp (List.mem_of_find?_eq_some h)).2

omit [DecidableEq R] in
theorem estimate {w u t : ℕ} (pos : 0 < n) (width : w ≤ b)
    (rem : t ≤ 4*(2*n+1) + 20*(b+1)*m) :
    1+(n+1)*(w+1)+t+(n+1) ≤ 20*(b+1)*(n+u+m) := by
  have e : (n+1)*(w+1) ≤ 2*n*(b+1) := by gcongr;omega
  have z : n ≤ n*(b+1) := by nlinarith
  nlinarith [Nat.zero_le (b*u)]

end

/-! The comparison theorem, including the case with no incident row.
The same rate multiplies the visits of the parent and every child. -/
section
variable {prev : Marks → S → Prop} {path : T → Picks} {p : Params F} {w w' : Walk}
  {s : S} {tail : List R} {rate : ℕ}
variable [Fintype R] {xs : List R}

omit [DecidableEq R] [Fintype R] in
theorem ask_eq (k : ℕ) (sh : Shelf F) (i j : ℕ) (book : Book) :
    ask (k+1) sh i j book =
      let v := rays (sh k) i j
      let p : Params F := ((v,first v,third v),k,sh)
      let w := atRow 0 (v.1.1+1) (beginPaint (book.1 k) (first v)) book
      let y := roll k p (if first v < v.1.1 then 2*v.1.1+1 else 0) w
      (account p y,1+(v.1.1+1)*((sh k).2.2.1+1)+y.2+(v.1.1+1)) := by
  unfold ask
  rw [visit];rfl

set_option maxHeartbeats 600000 in
theorem compare (st : Stable k prev)
    (sv : Serves k sh loc q prev path (20*(b+1))) (l : Listing loc xs)
    {x y : ℕ} (rv : rays (sh k) x y = v) (dsc : Matches v loc q c d)
    (size : v.1.1 = xs.length) (pos : 0 < xs.length) (width : (sh k).2.2.1 ≤ b)
    (h : MarksOK k loc prev book.1 (color,s)) :
    let r := ask (k+1) sh x y book
    let a := Stack.compare q xs c d (color,s)
    Echo (k+1) (MarksOK k loc prev) (trail k loc path) r.1 a ∧
      r.2 ≤ 20*(b+1)*a.visits := by
  dsimp only
  rw [ask_eq,rv]
  unfold Stack.compare
  dsimp only
  have init := dsc.first l size
  cases ha : (alpha q xs c d).rest.head? with
  | none =>
    rw [ha,slot] at init
    have e : ¬ first v < v.1.1 := by omega
    unfold alpha at ha
    rw [ha]
    simp only [e,↓reduceIte,roll,account]
    refine ⟨⟨attach st dsc.bound (h.1.beginPaint _) h.2,rfl,fun _ v => by contradiction⟩,?_⟩
    rw [size]
    have t := estimate (u := (alpha q xs c d).visits) (m := 0) (t := 0) pos width
      (by omega)
    simpa [alpha] using t
  | some a =>
    rw [ha,slot] at init
    let g := (gamma q xs c d a).rest.head?
    have g₀ : third v = slot loc v.1.1 g := by rw [size];exact dsc.third l size init
    have go := simulate (n := 2*v.1.1+1) (m := v.1.1+1) (g := g) st sv dsc
      (seek_active ha) (fun _ eq => seek_active eq)
      (h.1.beginPaint (loc a)) (begins _ _) h.2 l.order (by omega) (by omega)
    have e := dsc.bound a
    unfold alpha at ha
    rw [ha,init,g₀]
    simp only [e,↓reduceIte]
    rw [l.count,← size]
    refine ⟨⟨go.1.state,go.1.flag,go.1.pathAt⟩,?_⟩
    have w := estimate (u := (alpha q xs c d).visits + (gamma q xs c d a).visits)
      (show 0 < v.1.1 by omega) width go.2
    rw [← Nat.add_assoc v.1.1] at w
    exact w

end

end

end

/-! Scalar implementation of the source, the retry test, and the
class-map edits. A failed comparison changes a constant number of cells. -/
section

theorem fixed_key {z : X → Paint} {i : X → ℕ} (v : Fixed F z) (j : Fixed F i) :
    Fixed F (fun x => key (z x) (i x)) :=
  (v.snd.fst.get (v.fst.get j)).branch v.snd.snd (v.fst.get j)

theorem fixed_begin {c : X → Mem ℕ} {a : X → ℕ} (u : Fixed F c) (v : Fixed F a) :
    Fixed F (fun x => beginPaint (c x) (a x)) :=
  u.pair ((((Fixed.bit false).empty).put (u.get v) (.bit true)).pair (u.get v))

theorem fixed_join {z : X → Paint} {a b : X → ℕ} (u : Fixed F z) (v : Fixed F a)
    (w : Fixed F b) : Fixed F (fun x => joinPaint (z x) (a x) (b x)) :=
  u.fst.pair (((u.snd.fst.put (u.fst.get v) (.bit true)).put
    (u.fst.get w) (.bit true)).pair (fixed_key u v))

theorem fixed_incident {z : X → Rays F} {i : X → ℕ} (v : Fixed F z) (j : Fixed F i) :
    Fixed F (fun x => incident (z x) (i x)) :=
  (v.fst.snd.get j).both ((v.snd.fst.get j).isZero.neg.either (v.snd.snd.get j).isZero.neg)

theorem fixed_cross {z : X → Rays F} {i j : X → ℕ} (v : Fixed F z)
    (a : Fixed F i) (b : Fixed F j) : Fixed F (fun x => cross (z x) (i x) (j x)) :=
  (((v.snd.fst.get a).mul (v.snd.snd.get b)).sub
    ((v.snd.fst.get b).mul (v.snd.snd.get a))).isZero.neg

variable {p : X → Params F} {w : X → Walk}

theorem fixed_want (u : Fixed F p) (v : Fixed F w) :
    Fixed F (fun i => want (p i) (w i)) :=
  ((((v.fst.fst.lt u.fst.fst.fst.fst).both ((Fixed.num 0).lt v.fst.snd)).both
    v.snd.snd.fst.neg).both (fixed_incident u.fst.fst v.fst.fst)).both
    ((fixed_key v.snd.fst v.fst.fst).eq (fixed_key v.snd.fst u.fst.snd.fst)).neg

theorem fixed_enabled (u : Fixed F p) (v : Fixed F w) :
    Fixed F (fun i => enabled (p i) (w i)) :=
  (fixed_want u v).both ((fixed_cross u.fst.fst u.fst.snd.fst v.fst.fst).either
    (u.fst.snd.snd.lt u.fst.fst.fst.fst))

theorem fixed_pair (u : Fixed F p) (v : Fixed F w) :
    Fixed F (fun i => pairAt (p i) (w i)) :=
  let a := u.fst.snd.fst
  let b := v.fst.fst
  let g := u.fst.snd.snd
  (fixed_cross u.fst.fst a b).branch (a.pair b)
    (((fixed_key v.snd.fst a).eq (fixed_key v.snd.fst g)).by_test (b.pair g) (a.pair g))

theorem fixed_child : Fixed F (@child F _ _) :=
  ((fixed_enabled Fixed.left Fixed.right).pair (fixed_pair Fixed.left Fixed.right)).pair
    (Fixed.left.snd.snd.pair Fixed.right.snd.snd.snd)

theorem fixed_respond {r : X → Reply} (u : Fixed F p) (v : Fixed F w) (y : Fixed F r) :
    Fixed F (fun i => respond (p i) (w i) (r i)) := by
  have a := fixed_pair u v
  have j := fixed_join v.snd.fst a.fst a.snd
  have b := y.snd.fst.pair (y.snd.snd.put u.snd.fst a)
  have t := v.fst.fst.pair (Fixed.num 0)
  exact (fixed_enabled u v).branch
    (y.fst.branch (t.pair (v.snd.fst.pair ((Fixed.bit true).pair b)))
      ((v.fst.fst.pair (v.fst.snd.dec (.num 1))).pair (j.pair ((Fixed.bit false).pair y.snd))))
    ((fixed_want u v).branch (t.pair v.snd)
      (((v.fst.fst.inc (.num 1)).pair v.fst.snd).pair v.snd))

theorem fixed_low : Fixed F (@low F) := by
  have a := Fixed.var (F := F) (X := Request F)
  have u := (a.snd.fst.get (.num 0)).fst.snd
  have i := a.fst.snd.fst
  have j := a.fst.snd.snd
  exact (((u.get i).both (u.get j)).both (i.eq j).neg).pair a.snd.snd

end

/-! Every access to a delayed panel pays for its pending products.
The two scans at entry and the single class rewrite at exit are linear. -/
theorem paid_column (s : I → Slab F) (a : I → ℕ) (h : Budget U)
    (le : ∀ i, ((s i).1.1:ℝ)*((s i).2.2.1+1:ℝ) ≤ U i) :
    Paid F (fun i => (s i,a i)) (fun i => column (s i) (a i)) U := by
  let x := fun i => (s i,a i)
  have v := Paid.input (F := F) (a := x) (T := U)
  have g := v.fst.snd.snd.pair (v.fst.fst.fst.pair v.snd)
  have yes := g.seq (Buffered.paid_row _ _ _ h le)
  have no := g.seq (Buffered.paid_col _ _ _ h le)
  exact Paid.choose h v.fst.snd.fst (yes.pull Subtype.val) (no.pull Subtype.val)

theorem paid_first (u : I → Rays F) (h : Budget U) (le : ∀ i, ((u i).1.1:ℝ) ≤ U i) :
    Paid F u (fun i => (u i,first (u i),third (u i))) U := by
  have a : Paid F u (fun i => first (u i)) U :=
    Buffered.Duel.paid_seek Fixed.left.fst (fixed_incident Fixed.left Fixed.right) u h le
  have v := Fixed.var (F := F) (X := ((Rays F × ℕ) × ℕ))
  have t := (v.fst.fst.fst.snd.get v.snd).both (fixed_cross v.fst.fst v.fst.snd v.snd)
  have b := Buffered.Duel.paid_seek Fixed.left.fst.fst t
    (fun i => (u i,first (u i))) h le
  exact Paid.input.pair (a.pair ((Paid.input.pair a).seq b))

theorem fixed_prepare {s : X → Shelf F} {k : X → ℕ} {b : X → Book} {u : X → Rays F}
    {a g : X → ℕ} (v : Fixed F s) (j : Fixed F k) (r : Fixed F b)
    (w : Fixed F u) (l : Fixed F a) (m : Fixed F g) :
    Fixed F (fun x => prepare (s x) (k x) (b x) (u x) (a x) (g x)) := by
  have n := w.fst.fst
  have cost := (l.lt n).by_test (((Fixed.num 2).times n).inc (.num 1)) (.num 0)
  have slot := fixed_begin (r.fst.get j) l
  exact cost.pair (((w.pair (l.pair m)).pair (j.pair v)).pair
    (((Fixed.num 0).pair (n.inc (.num 1))).pair (slot.pair ((Fixed.bit false).pair r))))

theorem paid_prepare (x : I → Request F × ℕ) (h : Budget U)
    (le : ∀ i, (((x i).1.2.1 (x i).2).1.1:ℝ)*(((x i).1.2.1 (x i).2).2.2.1+1:ℝ) ≤ U i) :
    Paid F x (fun i =>
      let v := (x i).1
      let u := rays (v.2.1 (x i).2) v.1.2.1 v.1.2.2
      prepare v.2.1 (x i).2 v.2.2 u (first u) (third u)) U := by
  have v := Paid.input (F := F) (a := x) (T := U)
  have t := (Fixed.left.snd.fst.get Fixed.right).paid x h (F := F)
  have l := (t.pair v.fst.fst.snd.fst).seq (paid_column _ _ h le)
  have m := (t.pair v.fst.fst.snd.snd).seq (paid_column _ _ h le)
  have f := (t.fst.pair (l.pair m)).seq (paid_first _ h (fun i =>
    le_trans (le_mul_of_one_le_right (by positivity) (by simp)) (le i)))
  exact (v.pair f).thenFixed (fixed_prepare Fixed.left.fst.snd.fst Fixed.left.snd
    Fixed.left.fst.snd.snd Fixed.right.fst Fixed.right.snd.fst Fixed.right.snd.snd) h

/-! Compilation of every stack query into the arithmetic language,
including the work at inactive child slots. -/
theorem enter_paid :
    Paid F id (fun x : Request F × ℕ => enter x.1 x.2) (fun x => (fare x.1 x.2:ℝ)) := by
  let u := fun x : Request F × ℕ => (fare x.1 x.2:ℝ)
  have h : Budget u := by
    intro i;unfold u fare;split <;> push_cast <;> nlinarith
  have a := Fixed.var (F := F) (X := Request F × ℕ)
  apply Paid.choose h (a.fst.fst.fst.paid id h)
  · apply paid_prepare _ (h.pull Subtype.val)
    intro i
    simp only [id_eq,u,fare,show i.val.1.1.1 = true from i.property,↓reduceIte]
    push_cast
    nlinarith
  · have g := ((Fixed.num 0).pair (Fixed.bit false).empty).pair
      (((Fixed.lit (0:F)).empty).pair (Fixed.lit (0:F)).empty) (X := Request F × ℕ)
    exact (fixed_prepare a.fst.snd.fst a.snd a.fst.snd.snd g (.num 0) (.num 0)).paid _
      (h.pull Subtype.val)

theorem leave_paid :
    Paid F id (@leave F) (fun t => ((t.1.1.1.1.1+1:ℕ):ℝ)) := by
  let u := fun t : Trial F => ((t.1.1.1.1.1+1:ℕ):ℝ)
  have h : Budget u := by intro t;simp [u]
  have a := Fixed.var (F := F) (X := Trial F)
  have b := a.fst.fst.fst.fst.fst.payTab (.num 0) (fixed_key Fixed.left.snd.snd.fst
    Fixed.right) id h (by intro i;simp [u])
  have z := Fixed.var (F := F) (X := Trial F × Mem ℕ)
  have r := z.fst.snd.snd.snd
  exact (Paid.input.pair b).thenFixed
    (r.fst.pair ((r.snd.fst.put z.fst.fst.snd.fst z.snd).pair r.snd.snd)) h

theorem ready : (routine F).Ready F := by
  refine ⟨fixed_low,enter_paid,fixed_child,?_,leave_paid⟩
  exact Fixed.left.fst.pair (fixed_respond Fixed.left.fst Fixed.left.snd Fixed.right)

theorem query_paid :
    Paid F id (fun x : Request F × ℕ => ((routine F).visit x.2 x.1).1)
      (fun x => (((routine F).visit x.2 x.1).2:ℝ)) :=
  ready.paid

/-! Composition at a rectangular numerical layer and at the source.
The two orientations use the same query code and the same estimates. -/
section
open UMP.Root.Cursor
variable [DecidableEq R] {loc : R → ℕ} {q : Engine R S T}
  {a i e f : R} {c d : R → F} {g : Option R} {v : Rays F}
  {k j b n m : ℕ} {sh : Shelf F} {z : Paint} {book : Book} {color : R → R}
variable {prev : Marks → S → Prop} {path : T → Picks} {p : Params F} {w w' : Walk}
  {s : S} {tail : List R} {rate : ℕ}
variable {xs : List R} {A : J → R → F} {top : J → ℕ}

def cell (r : Slab F) (i j : ℕ) :=
  if r.2.1 then Buffered.atEntry r.2.2 j i else Buffered.atEntry r.2.2 i j

structure Holds (r : Slab F) (n : ℕ) (loc : R → ℕ) (top : J → ℕ) (A : J → R → F) :
    Prop where
  size : r.1.1 = n
  value : ∀ i j, cell r (loc i) (top j) = A j i

def Live (r : Slab F) (loc : R → ℕ) (a : R → Bool) : Prop :=
  ∀ i, r.1.2 (loc i) = a i

omit [DecidableEq F] [DecidableEq R] in
theorem Holds.columns {r : Slab F} (h : Holds r xs.length loc top A)
    (l : Listing loc xs) (i : R) (j : J) :
    column r (top j) (loc i) = A j i := by
  have t := l.lt i
  rw [← h.value i j]
  unfold column cell
  split <;> simp [Buffered.rowAt,Buffered.colAt,h.size,t]

omit [DecidableEq F] [DecidableEq R] in
theorem Holds.matches {r : Slab F} (h : Holds r xs.length loc top A)
    (l : Listing loc xs) (on : Live r loc q.active) (i j : J) :
    Matches (rays r (top i) (top j)) loc q (A i) (A j) := by
  refine ⟨l.inj,fun x => ?_,on,fun x => h.columns l x i,fun x => h.columns l x j⟩
  change loc x < r.1.1
  rw [h.size];exact l.lt x

theorem Serves.rise [Fintype R] (st : Stable k prev)
    (h : Serves k sh loc q prev path (20*(b+1))) (l : Listing loc xs)
    (u : Holds (sh k) xs.length loc top A)
    (on : Live (sh k) loc q.active) (width : (sh k).2.2.1 ≤ b) :
    Serves (k+1) sh top (q.step xs A) (MarksOK k loc prev)
      (trail k loc path) (20*(b+1)) := by
  rintro i j r ⟨clr,t⟩ hi hj hprev
  have pos : 0 < xs.length := by
    cases xs with
    | nil => simp [Engine.step] at hi
    | cons => simp
  exact compare st h l rfl (u.matches l on i j) u.size pos width hprev

def sourceMark (_ : Marks) (_ : Unit) := True
def sourceTrail (_ : Unit) : Picks := fun _ => (0,0)

theorem stable_zero : Stable 0 sourceMark := fun _ _ _ _ _ _ => trivial

theorem base {mask : R → Bool} (on : Live (sh 0) loc mask)
    (inj : Function.Injective loc) (w : ℕ) :
    Serves 0 sh loc (Stack.start mask) sourceMark sourceTrail (20*(w+1)) := by
  intro i j r z hi hj _
  have u : mask i = true := hi
  have v : mask j = true := hj
  refine ⟨⟨trivial,?_,fun _ _ m h => (Nat.not_lt_zero m h).elim⟩,?_⟩
  · change (low ((true,loc i,loc j),sh,r)).1 = ((Stack.start mask).ask i j z).out.isSome
    by_cases e : i = j
    · subst j;simp [low,Stack.start,initial]
    · simp [low,Stack.start,initial,u,v,on i,on j,inj.eq_iff,e]
  · change 1 ≤ 20*(w+1)*1
    omega

end

end NR53.Ladder
