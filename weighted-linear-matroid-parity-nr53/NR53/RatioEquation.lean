import NR53.UnionCost

/-! Weighted links for two-coordinate equations over any field. Each lookup follows the same path as the unweighted union forest, accumulating one coefficient per nontrivial link. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ratio
open Finset
variable {F X V : Type} [Field F] [DecidableEq F] {i j k n d r : ℕ}
    {U : Finset ℕ} {I : Type*} {T : I → ℝ}

section

abbrev State (F : Type) := Union.Links × Mem F × Mem Bool
abbrev Cell (F : Type) := ℕ × F
abbrev Val (F : Type) := ℕ → F

def start (F : Type) [Field F] : State F := (Union.empty,fun _ => 1,fun _ => false)

def action (s : State F) (c : Cell F) : Cell F :=
  let j := Union.up s.1 c.1
  (j,if c.1 = j then c.2 else c.2 * s.2.1 c.1)

def walk (s : State F) (n i : ℕ) : Cell F := scan (i,1) (fun _ => action s) n
def head (s : State F) (n i : ℕ) := Union.root s.1 n i
def coeff (s : State F) (n i : ℕ) :=
  if s.2.2 (head s n i) then 0 else (walk s n i).2
def view (s : State F) (n : ℕ) (t : Val F) (i : ℕ) := coeff s n i * t (head s n i)

def join (s : State F) (i j : ℕ) (c : F) : State F :=
  (Union.link s.1 i j (Union.key s.1 i),store s.2.1 j c,s.2.2)
def freeze (s : State F) (i : ℕ) : State F := (s.1,s.2.1,store s.2.2 i true)

variable {s : State F}

omit [DecidableEq F]
theorem walk_head (s : State F) (n i : ℕ) : (walk s n i).1 = head s n i := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (Union.up s.1) ih

theorem walk_same (a : Union.Path s.1 i j d) (h : Union.up s.1 j = j)
    (le : d ≤ n) : walk s n i = walk s d i := by
  induction n,le using Nat.le_induction with
  | base => rfl
  | succ n _ ih =>
    change action s (walk s n i) = _
    rw [ih,action,walk_head,show head s d i = j from a.reach,h,ite_eq_left rfl]
    exact Prod.ext ((walk_head s d i).trans a.reach).symm rfl

theorem walk_stays (a : Union.Path s.1 i j d) (h : Union.up s.1 k = k) (r : ℕ) (c : F) :
    walk (join s r k c) d i = walk s d i := by
  induction a with
  | nil => rfl
  | @extend q d path e ih =>
    have ne : q ≠ k := by rintro rfl; contradiction
    change action _ (walk _ d i) = action s (walk s d i)
    rw [ih]
    have x : (walk s d i).1 = q := (walk_head s d i).trans path.reach
    simp only [action,x,join,Union.up_other _ _ _ _ ne,store_other _ _ ne]

theorem walk_freeze (s : State F) (r n i : ℕ) :
    walk (freeze s r) n i = walk s n i := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (action s) ih

end

/-! A frozen component enforces zero. A strict weighted link multiplies its old coordinate exactly once, independent of how many remaining iterations stay at the root. -/
section
variable {s : State F}

omit [DecidableEq F]
theorem head_start (n i : ℕ) : head (start F) n i = i :=
  (Union.Path.nil (h := Union.empty) (i := i)).found rfl n (Nat.zero_le n)

theorem view_start (n : ℕ) (t : Val F) (i : ℕ) :
    view (start F) n t i = t i := by
  have h : walk (start F) n i = (i,1) :=
    walk_same (d := 0) .nil rfl (Nat.zero_le _)
  rw [view,coeff,h,head_start]
  exact one_mul _

theorem view_freeze (s : State F) (n r : ℕ) (t : Val F) (i : ℕ) :
    view (freeze s r) n t i = view s n (store t r 0) i := by
  have e : head (freeze s r) n i = head s n i := rfl
  by_cases a : head s n i = r
  · rw [view,coeff,e,a,view,a]
    simp [freeze]
  · rw [view,coeff,walk_freeze,e,view,coeff]
    simp only [freeze,store_other _ _ a]

theorem active_head (h : coeff s n i ≠ 0) : s.2.2 (head s n i) = false := by
  rw [coeff] at h
  split at h
  · contradiction
  · exact Bool.eq_false_iff.mpr (by assumption)

theorem view_other (p : Union.Path s.1 k r d) (b : d ≤ n)
    (h : Union.up s.1 r = r) (hj : Union.up s.1 j = j)
    (m : r ≠ j) (i : ℕ) (c : F) (t : Val F) :
    view (join s i j c) n t k = view s n (store t j (c*t i)) k := by
  have u : Union.Path (join s i j c).1 k r d := p.stays _ _ _ hj
  have a : Union.up (join s i j c).1 r = r :=
    (Union.up_other _ _ _ _ m).trans h
  have e : head (join s i j c) n k = r := u.found a n b
  have f : head s n k = r := p.found h n b
  rw [view,coeff,e,walk_same u a b,walk_stays p hj,view,coeff,
    walk_same p h b,f,store_other _ _ m]
  rfl

theorem view_below (p : Union.Path s.1 k j d) (b : d < n)
    (hi : Union.up s.1 i = i) (hj : Union.up s.1 j = j) (m : i ≠ j)
    (fi : s.2.2 i = false) (fj : s.2.2 j = false) (c : F) (t : Val F) :
    view (join s i j c) n t k = view s n (store t j (c*t i)) k := by
  have u : Union.Path (join s i j c).1 k i (d+1) := p.longer m _ hj
  have a : Union.up (join s i j c).1 i = i := (Union.up_other _ _ _ _ m).trans hi
  have e : head (join s i j c) n k = i := u.found a n b
  have f : head s n k = j := p.found hj n b.le
  rw [view,coeff,e,walk_same u a b,view,coeff,f,walk_same p hj b.le,store_same]
  have q : (walk s d k).1 = j := (walk_head _ _ _).trans p.reach
  change (if s.2.2 i then (0:F) else (action (join s i j c)
    (walk (join s i j c) d k)).2) * t i = _
  rw [walk_stays p hj]
  have v : Union.up (join s i j c).1 j = i := by simp [join,Union.up,Union.read,Union.link]
  rw [action,q,v,ite_eq_right m.symm,fi,fj]
  simp [join,mul_assoc]

end

/-! Linking by size bounds every path by a logarithm of the number of distinct endpoint addresses. The universe is a proof parameter only. -/
section

structure Stable (U : Finset ℕ) (n : ℕ) (s : State F) : Prop where
  limit : logFactor (Fintype.card ↥U) < n
  tree : ∃ b : ↥U → ↥U, Union.Represents Subtype.val b s.1

def Root (U : Finset ℕ) (n : ℕ) (s : State F) (i : ℕ) :=
  ∃ x ∈ U, head s n x = i

variable {s : State F}
omit [DecidableEq F]

theorem begin (h : logFactor U.card < n) : Stable U n (start F) :=
  ⟨by simpa using h, id,Union.singletons Subtype.val_injective⟩

omit [Field F] in
theorem Stable.frozen (h : Stable U n s) (i : ℕ) : Stable U n (freeze s i) :=
  ⟨h.limit,h.tree⟩

omit [Field F] in
theorem Stable.short (h : Stable U n s) (m : i ∈ U) :
    Union.up s.1 (head s n i) = head s n i ∧
    ∃ d < n, Union.Path s.1 i (head s n i) d := by
  obtain ⟨b,⟨t⟩⟩ := h.tree
  let v : ↥U := ⟨i,m⟩
  have e : head s n i = t.head v := t.head_eq v h.limit.le
  obtain ⟨d,p,c⟩ := t.short v
  rw [e]
  refine ⟨t.top _,d,lt_of_le_of_lt ?_ h.limit,p⟩
  exact Nat.le_log_of_pow_le (by decide) (c.trans
    ((Union.size_bound b v).trans (Nat.le_add_right _ _)))

omit [Field F] in
theorem Stable.root (h : Stable U n s) (m : Root U n s i) : Union.up s.1 i = i := by
  obtain ⟨x,hx,rfl⟩ := m
  exact (h.short hx).1

omit [Field F] in
theorem Stable.joined (h : Stable U n s) (a : Root U n s i) (b : Root U n s j)
    (ne : i ≠ j) (le : Union.mass s.1 j ≤ Union.mass s.1 i) (c : F) :
    Stable U n (join s i j c) := by
  obtain ⟨x,hx,rfl⟩ := a
  obtain ⟨y,hy,rfl⟩ := b
  obtain ⟨d,⟨t⟩⟩ := h.tree
  let u : ↥U := ⟨x,hx⟩
  let v : ↥U := ⟨y,hy⟩
  have p : head s n x = t.head u := t.head_eq u h.limit.le
  have q : head s n y = t.head v := t.head_eq v h.limit.le
  rw [p,q] at ne le ⊢
  have k := (t.equiv _ _).not.mp ne
  rw [t.weight,t.weight] at le
  refine ⟨h.limit,Union.join d u v,?_⟩
  change Union.Represents _ _ (Union.link s.1 _ _ (Union.key s.1 (t.head u)))
  rw [t.named]
  refine Union.link_ok t k le (.inl rfl) (fun _ m => Union.collected k m) ?_
  intro w m
  exact Union.outside (fun e => m (.inl e)) (fun e => m (.inr e))

end

/-! The numerical forest describes exactly the simultaneous solutions of its accepted scalar equations. Replacing a root coordinate is a single substitution on the free parameters. -/
section

abbrev Answer (F : Type) := Bool × State F
def Fits (U : Finset ℕ) (n : ℕ) (s : State F) (g t : Val F) :=
  ∀ v ∈ U, g v = view s n t v
def Realizes (U : Finset ℕ) (n : ℕ) (s : State F) (g : Val F) :=
  ∃ t, Fits U n s g t

structure Solves (U : Finset ℕ) (n : ℕ) (s : State F)
    (E : Val F → F) (w : Answer F) : Prop where
  stable : Stable U n w.2
  strict : w.1 = true ↔ ∃ t, E t ≠ 0
  exact : ∀ g, Realizes U n w.2 g ↔ ∃ t, Fits U n s g t ∧ E t = 0

variable {s r : State F} {E : Val F → F}
omit [DecidableEq F]

theorem Stable.view_joined (h : Stable U n s) (a : Root U n s i) (b : Root U n s j)
    (ne : i ≠ j) (fi : s.2.2 i = false) (fj : s.2.2 j = false)
    (c : F) (t : Val F) (v : ℕ) (m : v ∈ U) :
    view (join s i j c) n t v = view s n (store t j (c*t i)) v := by
  obtain ⟨u,d,l,p⟩ := h.short m
  by_cases e : head s n v = j
  · rw [e] at p
    exact view_below p l (h.root a) (h.root b) ne fi fj _ _
  · exact view_other p l.le u (h.root b) e _ _ _

theorem redundant (h : Stable U n s) (e : ∀ t, E t = 0) :
    Solves U n s E (false,s) :=
  ⟨h,by simp [e],fun g => by simp [e,Realizes]⟩

theorem substitute (h : Stable U n r) (fix : Val F → Val F)
    (nz : ∃ t, E t ≠ 0) (valid : ∀ t, E (fix t) = 0)
    (unchanged : ∀ t, E t = 0 → fix t = t)
    (apply : ∀ t v, v ∈ U → view r n t v = view s n (fix t) v) :
    Solves U n s E (true,r) := by
  refine ⟨h,iff_of_true rfl nz,fun g => ?_⟩
  constructor
  · rintro ⟨t,e⟩
    exact ⟨fix t,fun v m => (e v m).trans (apply t v m),valid t⟩
  · rintro ⟨t,e,q⟩
    refine ⟨t,fun v m => ?_⟩
    change g v = view r n t v
    rw [apply t v m,unchanged t q,e v m]

omit [Field F] in
theorem replace_val (t : Val F) {c : F} (e : t i = c) :
    store t i c = t := by
  funext x
  by_cases b : x = i
  · subst x;rw [store_same,e]
  · exact store_other _ _ b

end

/-! A zero, a single surviving root, and two distinct surviving roots are the only possibilities. Division is performed solely on a nonzero branch. -/
section

def one (s : State F) (i : ℕ) (a : F) : Answer F :=
  if a = 0 then (false,s) else (true,freeze s i)

def solve (s : State F) (i j : ℕ) (a b : F) : Answer F :=
  if i = j then one s i (a+b)
  else if a = 0 then one s j b
  else if b = 0 then one s i a
  else if Union.mass s.1 i < Union.mass s.1 j then (true,join s j i (-b/a))
  else (true,join s i j (-a/b))

variable {s : State F} {a b : F} {E : Val F → F}

theorem single (h : Stable U n s) (e : ∀ t, E t = a*t i) :
    Solves U n s E (one s i a) := by
  rw [one]
  split
  next z => exact redundant h (by simp [e,z])
  next nz =>
    refine substitute (h.frozen i) (fun t => store t i 0)
      ⟨fun _ => 1,by simp [e,nz]⟩ (by simp [e]) ?_ (fun t v _ => view_freeze _ _ _ _ _)
    exact fun t w => replace_val t ((mul_eq_zero.mp ((e t).symm.trans w)).resolve_left nz)

omit [DecidableEq F] in
theorem double (h : Stable U n s) (pi : Root U n s i) (pj : Root U n s j)
    (ne : i ≠ j) (le : Union.mass s.1 j ≤ Union.mass s.1 i)
    (fi : s.2.2 i = false) (fj : s.2.2 j = false)
    (nz : b ≠ 0) (e : ∀ t, E t = a*t i + b*t j) :
    Solves U n s E (true,join s i j (-a/b)) := by
  have eq (t : Val F) : E t = 0 ↔ t j = (-a/b)*t i := by
    rw [e,div_mul_eq_mul_div,eq_div_iff nz,neg_mul]
    rw [add_comm,add_eq_zero_iff_eq_neg,mul_comm b]
  refine substitute (h.joined pi pj ne le _) (fun t => store t j ((-a/b)*t i))
    ⟨store (fun _ => 0) j 1,by rw [e,store_same,store_other _ _ ne];simp [nz]⟩ ?_
    (fun t q => replace_val t ((eq _).mp q)) (h.view_joined pi pj ne fi fj _)
  intro t
  rw [eq,store_same,store_other _ _ ne]

theorem solve_ok (h : Stable U n s) (pi : Root U n s i) (pj : Root U n s j)
    (fi : a ≠ 0 → s.2.2 i = false) (fj : b ≠ 0 → s.2.2 j = false)
    (e : ∀ t, E t = a*t i + b*t j) : Solves U n s E (solve s i j a b) := by
  rw [solve]
  split
  next eq => exact single h (by simp [e,eq,add_mul])
  next ne =>
    split
    next z => exact single h (by simp [e,z])
    next az =>
      split
      next z => exact single h (by simp [e,z])
      next bz =>
        split
        next l => exact double h pj pi (Ne.symm ne) l.le (fj bz) (fi az) az (fun t => (e t).trans (add_comm _ _))
        next l => exact double h pi pj ne (le_of_not_gt l) (fi az) (fj bz) bz e

end

/-! Every chosen equation is certified by a separating assignment for the preceding equations. The updated components describe precisely the smaller solution set. -/
section

abbrev Line (F : Type) := Cell F × Cell F

def within (U : Finset ℕ) (a : Line F) := a.1.1 ∈ U ∧ a.2.1 ∈ U
def eval (a : Line F) (g : Val F) := a.1.2*g a.1.1 + a.2.2*g a.2.1

def insert (s : State F) (n : ℕ) (a : Line F) :=
  solve s (head s n a.1.1) (head s n a.2.1)
    (a.1.2 * coeff s n a.1.1) (a.2.2 * coeff s n a.2.1)

variable {s : State F} {a : Line F}

theorem all (h : Stable U n s) (m : within U a) :
    Solves U n s (fun t => eval a (view s n t)) (insert s n a) := by
  apply solve_ok h ⟨_,m.1,rfl⟩ ⟨_,m.2,rfl⟩
  · exact fun e => active_head (right_ne_zero_of_mul e)
  · exact fun e => active_head (right_ne_zero_of_mul e)
  · intro t
    simp only [eval,view,mul_assoc]

omit [DecidableEq F] in
theorem same {t g : Val F} (h : Fits U n s g t) (m : within U a) :
    eval a g = eval a (view s n t) := by rw [eval,eval,h _ m.1,h _ m.2]

theorem selected (h : Stable U n s) (m : within U a) :
    (insert s n a).1 = true ↔ ∃ g, Realizes U n s g ∧ eval a g ≠ 0 := by
  rw [(all h m).strict]
  constructor
  · rintro ⟨t,e⟩
    exact ⟨_,⟨t,fun _ _ => rfl⟩,e⟩
  · rintro ⟨g,⟨t,h⟩,e⟩
    exact ⟨t,(same h m).symm.trans_ne e⟩

theorem solutions (h : Stable U n s) (m : within U a) (g : Val F) :
    Realizes U n (insert s n a).2 g ↔ Realizes U n s g ∧ eval a g = 0 := by
  rw [(all h m).exact]
  constructor
  · rintro ⟨t,e,z⟩
    exact ⟨⟨t,e⟩,(same e m).trans z⟩
  · rintro ⟨⟨t,e⟩,z⟩
    exact ⟨t,e,(same e m).symm.trans z⟩

end

/-! Applying the scalar solver to an ordered list. The support universe may be sparse and the stored output is a sublist of actual input records. -/
section

abbrev Result (F V : Type) := State F × List V

def step (n : ℕ) (f : V → Line F) (v : V) (x : Result F V) : Result F V :=
  let a := insert x.1 n (f v)
  (a.2,if a.1 then v::x.2 else x.2)

def run (n : ℕ) (f : V → Line F) (l : List V) := l.foldr (step n f) (start F,[])
def selectedList (n : ℕ) (f : V → Line F) (l : List V) := (run n f l).2

def Covers (U : Finset ℕ) (f : V → Line F) (l : List V) :=
  ∀ v ∈ l, within U (f v)

def ZeroOn (f : V → Line F) (l : List V) (g : Val F) :=
  ∀ v ∈ l, eval (f v) g = 0

variable {f : V → Line F} {l : List V} {v : V} {g : Val F}

omit [Field F] [DecidableEq F] in
theorem Covers.tail (x : Covers U f (v::l)) : Covers U f l :=
  fun p m => x p (List.mem_cons_of_mem _ m)

omit [DecidableEq F] in
theorem zero_cons : ZeroOn f (v::l) g ↔ ZeroOn f l g ∧ eval (f v) g = 0 := by
  simp [ZeroOn,and_comm]

theorem stable (cap : logFactor U.card < n) (e : Covers U f l) :
    Stable U n (run n f l).1 := by
  induction l with
  | nil => exact begin cap
  | cons v l ih => exact (all (ih e.tail) (e v List.mem_cons_self)).stable

theorem realizes (cap : logFactor U.card < n) (e : Covers U f l) (g : Val F) :
    Realizes U n (run n f l).1 g ↔ ZeroOn f l g := by
  induction l with
  | nil =>
    refine iff_of_true ⟨g,fun v _ => (view_start n g v).symm⟩ ?_
    simp [ZeroOn]
  | cons v l ih =>
    rw [zero_cons,← ih e.tail]
    exact solutions (stable cap e.tail) (e v List.mem_cons_self) g

theorem keep (cap : logFactor U.card < n) (e : Covers U f (v::l)) :
    (insert (run n f l).1 n (f v)).1 = true ↔
      ∃ g, ZeroOn f l g ∧ eval (f v) g ≠ 0 := by
  rw [selected (stable cap e.tail) (e v List.mem_cons_self)]
  simp_rw [realizes cap e.tail]

theorem next (n : ℕ) (f : V → Line F) (v : V) (l : List V) :
    selectedList n f (v::l) =
    if (insert (run n f l).1 n (f v)).1 then v::selectedList n f l else selectedList n f l := rfl

theorem sublist (n : ℕ) (f : V → Line F) (l : List V) :
    List.Sublist (selectedList n f l) l := by
  induction l with
  | nil => exact .slnil
  | cons v l ih => rw [next]; split; exact .cons_cons _ ih;exact .cons _ ih

theorem zeros (cap : logFactor U.card < n) (e : Covers U f l) (g : Val F) :
    ZeroOn f (selectedList n f l) g ↔ ZeroOn f l g := by
  induction l with
  | nil => exact Iff.rfl
  | cons v l ih =>
    rw [next,zero_cons]
    split
    · rw [zero_cons,ih e.tail]
    next p =>
      rw [ih e.tail]
      exact ⟨fun h => ⟨h,by_contra fun nz => p ((keep cap e).mpr ⟨g,h,nz⟩)⟩,And.left⟩

end

end NR53.Ratio
