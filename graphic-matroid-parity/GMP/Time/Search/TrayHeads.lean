import GMP.Time.Search.PostHigh

/-!
# A bulk delivery by single-cell appends
-/

namespace GMP.Search.Tray

open GMP.Cost GMP.Queries.Digit Street Pouch Hub

variable {A B F : Type} {i j k r n b d x y : ℕ} {v : Array A} {q : Sheet B}
  {map : F × A → Run (ℕ × B)} {f : A → ℕ × B} {z : F} {a : A} {h : B} {l : List A}

abbrev Bin (F B : Type) := F × Bags B

def one (map : F × A → Run (ℕ × B)) (t : A × Bin F B) :=
  Cost.bind (map (t.2.1,t.1)) fun p =>
  Cost.frame Pouch.put (t.2.1,t.2.2,p)

def load (map : F × A → Run (ℕ × B)) (a : A) := Each.run (one map) a

theorem one_checked (p : Expr Bit map) (w : Scalar Bit B) :
    Checked Bit (one map) := by certify_cost [p,put_checked w]

theorem load_checked (p : Expr Bit map) (w : Scalar Bit B) (s : Scalar Bit A) (a : A) :
    Checked Bit (load map a) := Each.checked s (one_checked p w) _

structure Labels (map : F × A → Run (ℕ × B)) (z : F) (f : A → ℕ × B)
    (n b : ℕ) (l : List A) : Prop where
  eval : ∀ t ∈ l, (map (z,t)).1 = f t
  price : ∀ t ∈ l, (map (z,t)).2 ≤ b
  valid : ∀ t ∈ l, (f t).1 < n

theorem Labels.tail (m : Labels map z f n b (a::l)) : Labels map z f n b l :=
  ⟨fun _ h => m.eval _ (.tail _ h),fun _ h => m.price _ (.tail _ h),fun _ h => m.valid _ (.tail _ h)⟩

def loaded (q : Sheet B) (f : A → ℕ × B) (l : List A) :=
  l.foldl (fun q x => q.put (f x).1 (f x).2) q

theorem change (g : Ready q n) (m : Labels map z f n b l) :
    (Each.applyAll (one map) l (z,q.data)).1 = (z,(loaded q f l).data) ∧
    (Each.applyAll (one map) l (z,q.data)).2 ≤ (b+134)*l.length ∧
    Ready (loaded q f l) n ∧ mass n (loaded q f l).rows = mass n q.rows + l.length := by
  induction l generalizing q with
  | nil => exact ⟨rfl,by simp [Each.applyAll,ret],g,rfl⟩
  | cons a l ih =>
    have j := m.valid _ (.head _)
    have t := m.price _ (.head _)
    have c := m.eval _ (.head _)
    obtain ⟨u,v,r,d⟩ := ih (g.put j (f a).2) m.tail
    simp only [Each.applyAll,one,Cost.bind,c,Cost.frame,put_spec g j,u]
    refine ⟨rfl,?_,r,?_⟩
    · rw [List.length_cons,Nat.mul_succ]
      omega
    · change mass n (loaded (q.put _ _) f l).rows = _
      rw [d,List.length_cons]
      simp only [Sheet.put,mass_cons _ j]
      omega

end GMP.Search.Tray

/-!
# Support and cost of an indexed collection
-/

namespace GMP.Search.Tray

open GMP.Cost GMP.Queries.Digit Street Pouch Hub

variable {A B F : Type} {i j k r n b d x y : ℕ} {v : Array A} {q : Sheet B}
  {map : F × A → Run (ℕ × B)} {f : A → ℕ × B} {z : F} {a : A} {h : B} {l : List A}

theorem load_spec (a : A) (g : Ready q n) (m : Labels map z f n b v.toList) :
    ∃ c, load map a (v,z,q.data) = ((v,z,(loaded q f v.toList).data),c) ∧
      Ready (loaded q f v.toList) n ∧
      mass n (loaded q f v.toList).rows = mass n q.rows + v.size ∧
      c ≤ 4+(b+137)*v.size := by
  obtain ⟨p,y,r,s⟩ := change g m
  rw [Array.length_toList] at y s
  refine ⟨(Each.applyAll (one map) v.toList (z,q.data)).2+4+3*v.size,?_,r,s,?_⟩
  · rw [load,Each.run_eq,p]
  rw [Nat.add_mul] at y ⊢
  omega

theorem put_mem (q : Sheet B) (i j : ℕ) (t h : B) :
    h ∈ (q.put j t).rows i ↔ h ∈ q.rows i ∨ (j,t) = (i,h) := by
  by_cases c : j = i
  · subst i
    simp [Sheet.put,cons_now,eq_comm,or_comm]
  simp [Sheet.put,cons_other _ _ c,c]

theorem loaded_mem (q : Sheet B) (f : A → ℕ × B) (l : List A) (i : ℕ) (h : B) :
    h ∈ (loaded q f l).rows i ↔ h ∈ q.rows i ∨ ∃ t ∈ l, f t = (i,h) := by
  induction l generalizing q with
  | nil => simp [loaded]
  | cons x l ih =>
    change h ∈ (loaded (q.put _ _) f l).rows i ↔ _
    rw [ih,put_mem]
    simp [or_assoc,or_and_right,exists_or]

theorem loaded_array (q : Sheet B) (f : A → ℕ × B) (v : Array A) (i : ℕ) (h : B) :
    h ∈ (loaded q f v.toList).rows i ↔ h ∈ q.rows i ∨ ∃ t ∈ v, f t = (i,h) := by
  simp [loaded_mem]

theorem loaded_same (q : Sheet B) (f : A → ℕ × B) (l : List A)
    (m : ∀ t ∈ l, (f t).1 ≠ i) :
    (loaded q f l).rows i = q.rows i := by
  induction l generalizing q with
  | nil => rfl
  | cons x l ih =>
    change (loaded (q.put _ _) f l).rows i = _
    rw [ih _ (fun _ g => m _ (.tail _ g))]
    exact cons_other _ _ (m _ (.head _))

theorem erased (q : Sheet B) (i j : ℕ) (h : B) :
    h ∈ (q.reset i).rows j ↔ i ≠ j ∧ h ∈ q.rows j := by
  by_cases e : i = j
  · subst j
    simp [Sheet.reset,erase]
  simp [Sheet.reset,erase_other _ e,e]

end GMP.Search.Tray

/-!
# Two-index storage for pending turns
-/

namespace GMP.Search.Tray

open GMP.Cost GMP.Queries.Digit Street Pouch Hub Relay Post

variable {D D' : System} {L S T K J : Links} {W : Web} {P P' m m' : Sparse}
  {i j b d x y u v r n c : ℕ} {a : Array Ticket} {R : Sheet Pair} {H : Sheet ℕ}
  {τ σ : Stamp} {t : Ticket} {q : Edges} {z : Array ℕ}

def valid (n d x : ℕ) := d < n ∧ x < n
def addr (n d x : ℕ) := n*d+x

theorem addr_lt (h : valid n d x) : addr n d x < n*n := by
  have m := Nat.mul_le_mul_left n h.1
  rw [Nat.mul_succ] at m
  exact lt_of_lt_of_le (Nat.add_lt_add_left h.2 _) m

theorem addr_eq (h : valid n d x) (k : valid n u v) :
    addr n d x = addr n u v ↔ d = u ∧ x = v := by
  refine ⟨fun e => ?_,by rintro ⟨rfl,rfl⟩; rfl⟩
  have t := Nat.zero_lt_of_lt h.2
  have q (a l : ℕ) (p : l < n) : addr n a l / n = a := by
    rw [addr,Nat.add_comm,Nat.add_mul_div_left _ _ t,Nat.div_eq_of_lt p,zero_add]
  have d₁ := (q d x h.2).symm.trans ((congrArg (·/n) e).trans (q u v k.2))
  exact ⟨d₁,by rw [addr,addr,d₁] at e; exact Nat.add_left_cancel e⟩

def fits (n : ℕ) (t : Ticket) := valid n t.1.1 t.1.2
def place (n : ℕ) (t : Ticket) := (addr n t.1.1 t.1.2,t.2)

def address (z : ℕ × Ticket) :=
  Cost.bind (Cost.mul z.1 z.2.1.1) fun t =>
  Cost.bind (Cost.add t z.2.1.2) fun i =>
  ret (i,z.2.2)

theorem address_expr : Expr Bit address := by certify_cost

theorem address_spec (n : ℕ) (t : Ticket) :
    address (n,t) = (place n t,4) := rfl

def inscribe := Tray.load address ((0,0),(0,0))

theorem inscribe_checked : Checked Bit inscribe :=
  load_checked address_expr (.pair .index .index)
    (.pair (.pair .index .index) (.pair .index .index)) _

def deposit (R : Sheet Pair) (n : ℕ) (a : Array Ticket) := loaded R (place n) a.toList

theorem inscribe_spec (h : Ready R (n*n)) (k : ∀ t ∈ a, fits n t) :
    ∃ c, inscribe (a,n,R.data) = ((a,n,(deposit R n a).data),c) ∧
      Ready (deposit R n a) (n*n) ∧
      mass (n*n) (deposit R n a).rows = mass (n*n) R.rows+a.size ∧ c ≤ 4+141*a.size := by
  have v : Labels address n (place n) (n*n) 4 a.toList :=
    ⟨fun _ _ => rfl,fun _ _ => le_rfl,fun t p => addr_lt (k t (by simpa using p))⟩
  exact load_spec _ h v

theorem deposited (h : valid n d x) (k : ∀ t ∈ a, fits n t) :
    (i,j) ∈ (deposit R n a).rows (addr n d x) ↔
      (i,j) ∈ R.rows (addr n d x) ∨ ((d,x),(i,j)) ∈ a := by
  rw [deposit,loaded_array]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨⟨⟨u,v⟩,w⟩,p,e⟩
    obtain ⟨l,rfl⟩ := Prod.mk.inj e
    obtain ⟨rfl,rfl⟩ := (addr_eq (k _ p) h).mp l
    exact p
  exact fun p => ⟨_,p,rfl⟩

end GMP.Search.Tray

/-!
# The static list of high keys for each day
-/

namespace GMP.Search.Tray

open GMP.Cost GMP.Queries.Digit Street Pouch Hub Relay Post

variable {D D' : System} {L S T K J : Links} {W : Web} {P P' m m' : Sparse}
  {i j b d x y u v r n c : ℕ} {a : Array Ticket} {R : Sheet Pair} {H : Sheet ℕ}
  {τ σ : Stamp} {t : Ticket} {q : Edges} {z : Array ℕ}

def index (z : ℕ × Ticket) := ret z.2.1
def write := Tray.load index ((0,0),(0,0))
def included (H : Sheet ℕ) (a : Array Ticket) := loaded H Prod.fst a.toList

theorem index_expr : Expr Bit index := by certify_cost

theorem write_checked : Checked Bit write :=
  load_checked index_expr .index (.pair (.pair .index .index) (.pair .index .index)) _

theorem write_spec (h : Ready H n) (k : ∀ t ∈ a, fits n t) :
    ∃ c, write (a,n,H.data) = ((a,n,(included H a).data),c) ∧
      Ready (included H a) n ∧
      mass n (included H a).rows = mass n H.rows+a.size ∧ c ≤ 4+137*a.size :=
  load_spec _ h (show Labels index n Prod.fst n 0 a.toList from
    ⟨fun _ _ => rfl,fun _ _ => le_rfl,fun t p => (k t (by simpa using p)).1⟩)

theorem contains (H : Sheet ℕ) (a : Array Ticket) (d x : ℕ) :
    x ∈ (included H a).rows d ↔ x ∈ H.rows d ∨ ∃ i j, ((d,x),(i,j)) ∈ a := by
  rw [included,loaded_array]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨⟨t,i,j⟩,p,e⟩
    change t = (d,x) at e
    subst t
    exact ⟨_,_,p⟩
  rintro ⟨i,j,t⟩
  exact ⟨_,t,rfl⟩

abbrev Log := Bags Pair × Bags ℕ

def file (z : (Array Ticket × ℕ) × Log) : Run Log :=
  Cost.bind (Cost.frame inscribe (z.2.2,z.1.1,z.1.2,z.2.1)) fun p =>
  Cost.bind (Cost.frame write (p.2.2.2,p.2.1,p.2.2.1,p.1)) fun q =>
  ret (q.1,q.2.2.2)

theorem file_checked : Checked Bit file := by certify_cost [inscribe_checked,write_checked]

theorem file_spec (u : Ready R (n*n)) (h : Ready H n) (k : ∀ t ∈ a, fits n t) :
    ∃ c, file ((a,n),R.data,H.data) = (((deposit R n a).data,(included H a).data),c) ∧
      Ready (deposit R n a) (n*n) ∧ Ready (included H a) n ∧
      mass (n*n) (deposit R n a).rows = mass (n*n) R.rows+a.size ∧
      mass n (included H a).rows = mass n H.rows+a.size ∧
      c ≤ 10+278*a.size := by
  obtain ⟨d,v,g,f,p⟩ := inscribe_spec u k
  obtain ⟨e,w,l,y,b⟩ := write_spec h k
  refine ⟨d+(e+0+1)+1,?_,g,l,f,y,by omega⟩
  simp only [file,Cost.bind,Cost.frame,ret,v,w]

end GMP.Search.Tray

