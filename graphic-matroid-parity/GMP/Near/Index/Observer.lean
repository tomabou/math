import GMP.Near.Reps.Miss

/-!
# Paying for carrying and lazy list deletion

A geometric index carries one unit of credit per unexamined
list link. Each unit of deferred carrying pays for the geometric
merge and every future list link created at that merge.
-/

namespace GMP.Near.Index

open GMP.Near.Geo

structure Plan where
  dim : Dim
  rate : ℕ

namespace Plan

def balance (u : Plan) (n r : ℕ) :=
  u.rate*(r+(u.dim.lists+1)*later u.dim n)

def levy (u : Plan) := u.rate*((u.dim.lists+1)*(u.dim.h+1)+1)

variable {u : Plan} {n t r b c : ℕ}

theorem initial (u : Plan) : u.balance 0 0 = 0 := by
  simp only [balance,later,pending,Nat.mul_zero,Nat.zero_sub,Nat.add_zero]

theorem identity (u : Plan) (n r : ℕ) :
    u.rate*toll u.dim n + u.balance (n+1) (r+growth u.dim n) =
      u.balance n r+u.levy := by
  have a := pending_next n (u.dim.h+1)
  have b := congrArg ((u.dim.lists+1)*·) a
  simp only [balance,levy,← Nat.mul_add,toll,growth,later]
  rw [Nat.mul_add,Nat.mul_add (u.dim.lists+1) (pending n (u.dim.h+1)),
    Nat.succ_mul,Nat.mul_comm u.dim.lists] at b
  congr 1
  omega

theorem collect (price : c ≤ u.rate*toll u.dim n) (eq : u.balance n r = b) :
    c + u.balance (n+1) (r+growth u.dim n) ≤ b+u.levy :=
  (Nat.add_le_add_right price _).trans_eq ((u.identity n r).trans (by rw [eq]))

theorem withdraw (price : c+u.rate*t ≤ u.rate*r+u.rate) (eq : u.balance n r = b) :
    c + u.balance n t ≤ b+u.rate := by
  rw [← eq,balance,balance,Nat.mul_add,Nat.mul_add]
  omega

end Plan

structure Held (u : Plan) (V : Live) (s : Shelf) (t b : ℕ) : Prop where
  fixed : (data s).1 = u.dim
  room : size (data s) + t ≤ u.dim.space
  trust : ∃ r, Valid s V r ∧ u.balance (size (data s)) r = b

variable {u : Plan} {V W : Live} {s z : Shelf} {t b r c : ℕ} {x : Point}

theorem Held.empty (a : u.dim.Exact) (V : Live) (le : t ≤ u.dim.space) :
    Held u V (Geo.empty u.dim) t 0 :=
  ⟨rfl,(Nat.zero_add _).trans_le le,0,empty_valid a V,u.initial⟩

theorem Held.trim (h : Held u V s t b) (le : r ≤ t) : Held u V s r b :=
  ⟨h.fixed,(Nat.add_le_add_left le _).trans h.room,h.trust⟩

theorem Held.narrow (h : Held u V s t b)
    (f : ∀ j < size (data s), W (tag (data s) j) → V (tag (data s) j)) :
    Held u W s t b := by
  obtain ⟨r,ok,eq⟩ := h.trust
  exact ⟨h.fixed,h.room,r,ok.restrict f,eq⟩

theorem Held.openSpace (h : Held u V s (t+1) b) : size (data s) < (data s).1.space := by
  rw [h.fixed]
  exact (Nat.lt_succ_of_le (Nat.le_add_right _ t)).trans_le h.room

theorem Held.deposit (h : Held u V s (t+1) b)
    (eq : u.balance (size (data s)) r = b)
    (e : Extension (data s) x (data z))
    (v : Valid z V (r+growth (data s).1 (size (data s))))
    (price : c ≤ u.rate*toll (data s).1 (size (data s))) :
    ∃ b', Held u V z t b' ∧ c+b' ≤ b+u.levy := by
  rw [h.fixed] at price v
  have a := u.collect price eq
  refine ⟨_,⟨e.same.trans h.fixed,?_,_,v,?_⟩,a⟩
  · have := h.room
    rw [e.num]
    omega
  rw [e.num]

theorem Held.redeem (h : Held u V s t b)
    (eq : u.balance (size (data s)) r = b)
    (same : z.1 = s.1) {l : ℕ}
    (v : Valid z V l) (price : c+u.rate*l ≤ u.rate*r+u.rate) :
    ∃ b', Held u V z t b' ∧ c+b' ≤ b+u.rate := by
  have e : data z = data s := congrArg Prod.fst same
  refine ⟨_,⟨e ▸ h.fixed,e ▸ h.room,l,v,?_⟩,u.withdraw price eq⟩
  rw [e]

end GMP.Near.Index

namespace GMP.Near.Index

open GMP.Near.Geo GMP.Near.Micro

variable {E : Type} {u : Plan} {V : Live} {s : Shelf} {t b r c : ℕ}

def Writes (u : Plan) :=
  ∀ x s V t b, Held u V s (t+1) b →
    let z := record (x,s)
    Extension (data s) x (data z.1) ∧
      ∃ b', Held u V z.1 t b' ∧ z.2+b' ≤ b+u.levy

def Reads (g : Observer E) (u : Plan) (c : ℕ) :=
  ∀ (x : Request E) s V t b (T : Test (data s) V x.2),
    Held u V s t b → Evaluates T g x.1 c →
      let z := ask g (x,s)
      data z.1.1 = data s ∧ Found T z.1.2 ∧
        ∃ b', Held u V z.1.1 t b' ∧ z.2+b' ≤ b+u.rate

theorem write_limit : ∃ B, Poly Dim.work B ∧ ∀ u, B u.dim ≤ u.rate → Writes u := by
  obtain ⟨B,m,w⟩ := record_spec
  refine ⟨B,m,?_⟩
  intro u price x s V t b h
  obtain ⟨r,g,eq⟩ := h.trust
  obtain ⟨e,ok,paid⟩ := w x s V r g h.openSpace
  have cap : B (data s).1 ≤ u.rate := (congrArg B h.fixed).trans_le price
  exact ⟨e,h.deposit eq e ok (paid.trans (Nat.mul_le_mul_right _ cap))⟩

theorem read_limit (g : Observer E) :
    ∃ B, Poly Dim.work B ∧ ∀ u c, B u.dim*(c+1) ≤ u.rate → Reads g u c := by
  obtain ⟨B,m,w⟩ := ask_spec g
  refine ⟨B,m,?_⟩
  intro u c price x s V t b T h eval
  obtain ⟨r,ok,eq⟩ := h.trust
  obtain ⟨same,pay⟩ := w x s V c r T ok eval
  have cap : B (data s).1*(c+1) ≤ u.rate := by rw [h.fixed]; exact price
  obtain ⟨l,_,v,found,bound⟩ := (pay.raise cap).more cap
  exact ⟨congrArg Prod.fst same,found,h.redeem eq same v bound⟩

theorem service (g : Observer E) : ∃ B, Poly Dim.work B ∧
    ∀ u c, B u.dim*(c+1) ≤ u.rate → Writes u ∧ Reads g u c := by
  obtain ⟨A,a,x⟩ := write_limit
  obtain ⟨B,b,y⟩ := read_limit g
  refine ⟨_,a.add b,?_⟩
  intro u c h
  change (A u.dim+B u.dim)*(c+1) ≤ _ at h
  rw [Nat.add_mul,Nat.mul_succ (A u.dim)] at h
  exact ⟨x _ (by omega),y _ _ (by omega)⟩

end GMP.Near.Index

/-!
# Coordinates with immutable descriptors and mutable endpoint colors
-/

namespace GMP.Near.Index

open GMP.Near.Geo GMP.Near.Reps

abbrev Features := ℕ → ℕ → ℕ → ℕ → ℕ → ℕ

structure Form where
  plan : Plan
  feature : Features
  rep : Bool
  visible : ℕ → Prop

def keys (f : Features) (p : Palette) (w : Tag) :=
  f w.2.2.1 w.2.2.2 (hue p w.2.2.1) (hue p w.2.2.2)

def live (a : Form) (p : Palette) (w : Tag) := Timely p w ∧ a.visible w.1

def Fit (d : Cell.Chart) (p : Palette) (a : Form) (w : Tag) (f : ℕ → ℕ) :=
  w.2.1 ≤ p.1 ∧ (Timely p w →
    Sound d p a.rep w.1 w.2.2.1 w.2.2.2 ∧
      ∀ i < a.plan.dim.k, f i = keys a.feature p w i)

def Coded (d : Cell.Chart) (p : Palette) (a : Form) (x : Data) :=
  ∀ j < size x, Fit d p a (tag x j) (fun i => coord x i j)

def Lists (s : Shelf) (w : Tag) := ∃ j < size (data s), tag (data s) j = w

def Kept (d : Cell.Chart) (p : Palette) (a : Form) (s : Shelf) (t b : ℕ) :=
  Coded d p a (data s) ∧ Held a.plan (live a p) s t b

variable {d : Cell.Chart} {p : Palette} {a : Form} {s y : Shelf} {i j k c b t : ℕ}
  {w : Tag} {x z : Data} {h : Point} {f : ℕ → ℕ}

theorem Fit.paint (v : Fit d p a w f) (ok : Reps.Ready (Cell.length d) p)
    (hi : i < Cell.length d) (c : ℕ) : Fit d (change p i c) a w f := by
  refine ⟨Nat.le_succ_of_le v.1,?_⟩
  intro fresh
  obtain ⟨good,val⟩ := v.2 (fresh.back ok hi v.1)
  have ne := departed ok hi v.1 fresh.1
  have diff := departed ok hi v.1 fresh.2
  refine ⟨Sound.keep (l := w.2.1) ok hi v.1 fresh good,?_⟩
  intro j hj
  rw [val j hj,keys,keys,hue_keep ne,hue_keep diff]

theorem Coded.insert (v : Coded d p a x) (cap : x.1 = a.plan.dim)
    (u : Fit d p a h.1 (get h.2)) (e : Extension x h z) : Coded d p a z := by
  intro j hj
  rw [e.num] at hj
  rcases (Nat.le_of_lt_succ hj).eq_or_lt with rfl|small
  · rw [e.item]
    refine ⟨u.1,fun live => ⟨(u.2 live).1,?_⟩⟩
    intro i hi
    dsimp only
    rw [e.value i (hi.trans_eq (congrArg Dim.k cap.symm))]
    exact (u.2 live).2 i hi
  rw [e.tags j small]
  have old := v j small
  refine ⟨old.1,fun live => ⟨(old.2 live).1,?_⟩⟩
  intro i hi
  dsimp only
  rw [e.coords i (hi.trans_eq (congrArg Dim.k cap.symm)) _ small]
  exact (old.2 live).2 i hi

theorem Kept.empty (d : Cell.Chart) (p : Palette) (a : Form) (valid : a.plan.dim.Exact)
    (le : t ≤ a.plan.dim.space) : Kept d p a (Geo.empty a.plan.dim) t 0 :=
  ⟨fun _ h => (Nat.not_lt_zero _ h).elim,Held.empty valid _ le⟩

theorem Kept.trim (v : Kept d p a s t b) (le : k ≤ t) : Kept d p a s k b :=
  ⟨v.1,v.2.trim le⟩

theorem Kept.paint (v : Kept d p a s t b) (ok : Reps.Ready (Cell.length d) p)
    (hi : i < Cell.length d) (c : ℕ) : Kept d (change p i c) a s t b :=
  ⟨fun j hj => (v.1 j hj).paint ok hi c,v.2.narrow
    (fun j hj h => ⟨h.1.back ok hi (v.1 j hj).1,h.2⟩)⟩

theorem Kept.restrict (v : Kept d p a s t b) {P : ℕ → Prop} (le : ∀ i, P i → a.visible i) :
    Kept d p {a with visible := P} s t b :=
  ⟨v.1,v.2.narrow (fun _ _ h => ⟨h.1,le _ h.2⟩)⟩

theorem Kept.insert (v : Kept d p a s (t+1) b) (w : Writes a.plan)
    (u : Fit d p a h.1 (get h.2)) :
    let z := record (h,s)
    ∃ b', Kept d p a z.1 t b' ∧ z.2+b' ≤ b+a.plan.levy ∧
      (∀ r, Lists s r → Lists z.1 r) ∧ Lists z.1 h.1 := by
  obtain ⟨ext,b',ok,pay⟩ := w h s _ t b v.2
  have lt : size (data s) < size (data (record (h,s)).1) := by rw [ext.num]; omega
  refine ⟨b',⟨v.1.insert v.2.fixed u ext,ok⟩,pay,?_,_,lt,ext.item⟩
  rintro _ ⟨j,hj,rfl⟩
  exact ⟨j,hj.trans lt,ext.tags _ hj⟩

end GMP.Near.Index

/-!
# Reducing a current-record test to geometric comparisons
-/

namespace GMP.Near.Index

open GMP.Near.Geo GMP.Near.Reps

structure Rule where
  accepts : Tag → Prop
  result : ℕ → Prop

def Correct (d : Cell.Chart) (p : Palette) (a : Form) (w : Tag) :=
  live a p w ∧ Sound d p a.rep w.1 w.2.2.1 w.2.2.2

def Match (p : Palette) (a : Form) (q : Array ℕ) (w z : Tag) :=
  ∀ i < a.plan.dim.k, keys a.feature p w i < get q i ↔ keys a.feature p z i < get q i

def Rule.consistent (r : Rule) (d : Cell.Chart) (p : Palette) (a : Form) (q : Array ℕ) :=
  ∀ w z, Correct d p a w → Correct d p a z → Match p a q w z →
    (r.accepts w ↔ r.accepts z)

def Rule.tests {E : Type} (r : Rule) (d : Cell.Chart) (p : Palette) (a : Form)
    (g : Observer E) (e : E) (c : ℕ) :=
  ∀ w, let y := g.call (e,w)
    y.2 ≤ c ∧ (y.1.1 = true ↔ live a p w) ∧
      (Correct d p a w → (y.1.2 ≠ 0 ↔ r.accepts w) ∧ (y.1.2 ≠ 0 → r.result y.1.2))

def Rule.answer (r : Rule) (p : Palette) (a : Form) (s : Shelf) (k : ℕ) :=
  (k ≠ 0 → r.result k) ∧
    (k = 0 → ∀ w, Lists s w → live a p w → ¬r.accepts w)

variable {E : Type} {d : Cell.Chart} {p : Palette} {a : Form} {s y : Shelf}
  {r : Rule} {t b c : ℕ} {q : Array ℕ} {g : Observer E} {e : E}

def criterion (h : Kept d p a s t b) (f : r.consistent d p a q) :
    Test (data s) (live a p) q where
  accepts j := r.accepts (tag (data s) j)
  result := r.result
  same := by
    intro j hj l hl v u eq
    obtain ⟨x,y⟩ := (h.1 j hj).2 v.1
    obtain ⟨z,w⟩ := (h.1 l hl).2 u.1
    apply f _ _ ⟨v,x⟩ ⟨u,z⟩
    intro i hi
    have low := hi.trans_eq (congrArg Dim.k h.2.fixed.symm)
    rw [← y i hi,← w i hi]
    exact eq i low

theorem evaluate (h : Kept d p a s t b) (f : r.consistent d p a q)
    (v : r.tests d p a g e c) : Evaluates (criterion h f) g e c := by
  intro j hj
  obtain ⟨cost,flag,ok⟩ := v (tag (data s) j)
  exact ⟨cost,flag,fun current => ok ⟨current,((h.1 _ hj).2 current.1).1⟩⟩

theorem found {k : ℕ} (h : Kept d p a s t b) (f : r.consistent d p a q)
    (v : Found (criterion h f) k) : r.answer p a s k := by
  refine ⟨v.1,?_⟩
  rintro z _ ⟨j,hj,rfl⟩ live
  exact v.2 z j hj live

theorem Kept.ask (h : Kept d p a s t b) (u : Reads g a.plan c)
    (v : r.tests d p a g e c) (f : r.consistent d p a q) :
    let z := Geo.ask g ((e,q),s)
    data z.1.1 = data s ∧ r.answer p a s z.1.2 ∧
      ∃ b', Kept d p a z.1.1 t b' ∧ z.2+b' ≤ b+a.plan.rate := by
  obtain ⟨eq,w,b',ok,pay⟩ := u (e,q) s _ t b (criterion h f) h.2 (evaluate h f v)
  exact ⟨eq,found h f w,b',⟨eq ▸ h.1,ok⟩,pay⟩

end GMP.Near.Index
