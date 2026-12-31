import NR53.ChoiceBoth
import NR53.RecoverReturn

/-! One reserved scalar position per slot followed by the available physical directions. A test is pulled back by a scan of its side only. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Substitute
open Matrix Finset Skew Wedge Wedge.Recover
variable {F Y : Type} [Field F]

section

abbrev Pool (F : Type) := (ℕ × ℕ) × Mem ℕ × Mem ℕ × Mem Bool × Mem Bool × Mem F
namespace Pool
variable (x : Pool F)
def n := x.1.1
def t := x.1.2
def o := x.2.1
def pos := x.2.2.1
def active := x.2.2.2.1
def free := x.2.2.2.2.1
def start := x.2.2.2.2.2

def real (j k : ℕ) : Prop := x.n ≤ k ∧ x.o k = j
instance (j k : ℕ) : Decidable (x.real j k) := by unfold real; infer_instance

def gatherAt (j : ℕ) (z : Mem F) :=
  scan (fun _ => 0) (fun k u => if x.real j k then
    store u (x.pos k) (u (x.pos k)+z k) else u)
def pull (j : ℕ) (z : Mem F) := x.gatherAt j z x.t
def send (j : ℕ) (d : F) (v : Mem F) :=
  tab (0:F) x.t (fun k => if k = j then d else if k < x.n then 0 else v (x.pos k))

def atN (N : ℕ) (v : Mem F) : Fin N → F := fun i => v i.val

theorem gather_eq (j : ℕ) (z : Mem F) (t i : ℕ) :
    x.gatherAt j z t i = ∑ k ∈ range t, if x.real j k ∧ x.pos k=i then z k else 0 := by
  induction t with
  | zero => simp [gatherAt,scan]
  | succ t ih =>
    change (if x.real j t then store (x.gatherAt j z t) (x.pos t)
      (x.gatherAt j z t (x.pos t)+z t) else x.gatherAt j z t) i = _
    rw [sum_range_succ]
    by_cases a : x.real j t
    · by_cases b : x.pos t=i
      · subst i; simp [a,ih]
      rw [ite_eq_left a,store_other _ _ (Ne.symm b)]
      simp [b,ih]
    simp [a,ih]

theorem pull_eq (j : ℕ) (z : Mem F) (i : ℕ) :
    x.pull j z i = ∑ k : Fin x.t, if x.real j k.val ∧ x.pos k.val=i then z k.val else 0 := by
  rw [pull,gather_eq]
  exact (Fin.sum_univ_eq_sum_range (fun k => if x.real j k ∧ x.pos k=i then z k else 0)
    x.t).symm

variable {x} {j N : ℕ} {z v : Mem F} {d : F}

structure Owns (x : Pool F) (N j : ℕ) : Prop where
  slot : j < x.n
  dim : x.n ≤ x.t
  head : ∀ k < x.n, x.o k = k
  existsAt : ∀ k < x.t, x.real j k → x.pos k < N

theorem from_pull {i : ℕ} (b : x.pull j z i ≠ 0) :
    ∃ k < x.t, x.real j k ∧ x.pos k = i := by
  rw [pull_eq] at b
  by_contra c
  apply b
  apply Finset.sum_eq_zero
  intro k _
  exact ite_eq_right (fun m => c ⟨k.val,k.isLt,m⟩)

theorem Owns.dot (a : Owns x N j) (z v : Mem F) :
    atN N (x.pull j z) ⬝ᵥ atN N v =
      ∑ k : Fin x.t, if x.real j k.val then z k.val * v (x.pos k.val) else 0 := by
  unfold dotProduct atN
  simp_rw [pull_eq,Finset.sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  by_cases b : x.real j k.val
  · let i : Fin N := ⟨x.pos k.val,a.existsAt _ k.isLt b⟩
    rw [Finset.sum_eq_single i]
    · simp [i,b]
    · intro l _ e
      have t : x.pos k.val ≠ l.val := fun h => e (Fin.ext h.symm)
      simp [t]
    · simp
  simp [b]

end Pool

end

/-! The actual test applied to a substituted coordinate is the scalar coefficient times its empty component plus the pulled-back physical test. -/
namespace Pool
variable {x : Pool F} {j N : ℕ} {z v : Mem F} {d : F}

section

def Same (x : Pool F) (j : ℕ) (w v : Mem F) :=
  ∀ i < x.t, x.o i = j → w i = v i

theorem Same.eq {w : Mem F} (h : x.Same j w v) (z : Mem F) :
    value x.t j x.o z w = value x.t j x.o z v := by
  apply sum_congr rfl
  intro i _
  by_cases e : x.o i.val = j
  · simp [e,h _ i.isLt e]
  simp [e]

theorem Owns.value (a : Owns x N j) (z : Mem F) (d : F) (v : Mem F) :
    Substitute.value x.t j x.o z (x.send j d v) =
      z j * d + atN N (x.pull j z) ⬝ᵥ atN N v := by
  rw [a.dot]
  let r : Fin x.t := ⟨j,a.slot.trans_le a.dim⟩
  have s : z j * d = ∑ k : Fin x.t, if k = r then z j * d else 0 := by simp
  conv_rhs => rw [s,← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  rw [send,tab_in _ _ k.isLt]
  by_cases e : k=r
  · subst k
    have t := a.slot
    simp [r,real,not_le_of_gt t,a.head j t]
  have u : k.val ≠ j := fun q => e (Fin.ext q)
  by_cases b : k.val < x.n
  · simp [b,e,u,real,not_le_of_gt b]
  by_cases f : x.o k.val = j <;> simp [b,e,u,real,le_of_not_gt b,f]

structure Band (x : Pool F) (j : ℕ) (p s : Fin N → ℤ)
    (h : Fin N) (L : Set (Fin N)) (w b : ℤ) : Prop extends Owns x N j where
  flexible : x.active j = true
  zero : x.free j = true ↔ p h+w = 0 ∧ s h+b = 0
  dir : ∀ k, k < x.t → x.real j k → ∀ i : Fin N, x.pos k = i.val →
    i ∈ L ∧ i ≠ h ∧ p i = w ∧ s i = b
  first : ∃ v, Same x j x.start (x.send j 0 v)

variable {p s : Fin N → ℤ} {h : Fin N} {L : Set (Fin N)} {w b : ℤ}

theorem Band.test (u : Band x j p s h L w b)
    (a : value x.t j x.o z x.start = 1) :
    Query p s h L w b (atN N (x.pull j z)) := by
  obtain ⟨v,m⟩ := u.first
  rw [m.eq,u.toOwns.value,mul_zero,zero_add] at a
  refine ⟨fun e => ?_,fun i v => ?_⟩
  · rw [e,zero_dotProduct] at a
    exact zero_ne_one a
  obtain ⟨k,g,t,r⟩ := from_pull v
  exact u.dir k g t i r

end

/-! The empty support bypass uses a genuine empty coefficient. Otherwise there is one physical query and the replacement has ratio one, even when its scalar coefficient is nonzero. -/
section
variable [DecidableEq F] {p s : Fin N → ℤ} {h : Fin N}
  {L : Set (Fin N)} {w b : ℤ}

abbrev Bundle (F Y : Type) := F × Mem F × Y
abbrev Child (F Y : Type) := ℕ → Mem F → Bundle F Y

def empty (F : Type) [Field F] (y : Y) : Bundle F Y := (1,fun _ => 0,y)
def bypass (x : Pool F) (j : ℕ) (z : Mem F) := x.free j && !decide (z j = 0)

def take (x : Pool F) (j : ℕ) (r : Bundle F Y) : Pick F (Bundle F Y) :=
  (x.send j r.1 r.2.1,r)

def act (x : Pool F) (y : Y) (g : Child F Y) : Resolve F (Bundle F Y) :=
  fun j z =>
    if x.active j then x.take j (if x.bypass j z then empty F y else g j (x.pull j z))
    else (x.start,empty F y)

def Good (x : Pool F) (j : ℕ) (P : Y → FamilyOut F (Fin N))
    (p s : Fin N → ℤ) (h : Fin N) (L : Set (Fin N)) (w b : ℤ)
    (r : Pick F (Bundle F Y)) :=
  r = x.take j r.2 ∧ Recover.Graded (P r.2.2.2) p s h L w b r.2.1 (atN N r.2.2.1)

structure Service (x : Pool F) (j : ℕ) (P : Y → FamilyOut F (Fin N))
    (p s : Fin N → ℤ) (h : Fin N) (L : Set (Fin N)) (w b : ℤ)
    (y : Y) (g : Child F Y) : Prop extends Band x j p s h L w b where
  emptyOk : P y 0 0 1 1
  returnOk : ∀ z, Query p s h L w b (atN N z) →
    let r := g j z
    Recover.Graded (P r.2.2) p s h L w b r.1 (atN N r.2.1) ∧
      atN N z ⬝ᵥ atN N r.2.1 = 1

variable {P : Y → FamilyOut F (Fin N)} {y : Y} {g : Child F Y}

theorem Service.pass (a : Service x j P p s h L w b y g) :
    Pass x.t x.o x.start (x.act y g) (fun i => Good x i P p s h L w b) j := by
  intro z u
  have q := a.toBand.test u
  unfold act
  rw [ite_eq_left a.flexible]
  by_cases e : x.bypass j z = true
  · rw [ite_eq_left e]
    have l : x.free j = true ∧ z j ≠ 0 := by simpa [bypass] using e
    obtain ⟨o,t⟩ := a.zero.mp l.1
    refine ⟨?_,rfl,?_,?_,fun _ => ⟨o,t⟩⟩
    · change value _ _ _ _ (x.send j 1 (fun _ => 0)) ≠ 0
      rw [a.toOwns.value]
      simpa [atN,dotProduct] using l.2
    · exact ⟨1,1,one_ne_zero,by
        change P y (p h+w) (s h+b) 1 ((1:F) • blade h (1:F) 0)
        simpa [blade,o,t] using a.emptyOk⟩
    · intro i m
      exact (m rfl).elim
  rw [ite_eq_right e]
  obtain ⟨r,v⟩ := a.returnOk _ q
  let c := g j (x.pull j z)
  have m : z j * c.1 = 0 := by
    by_cases k : c.1 = 0
    · rw [k,mul_zero]
    have d := a.zero.mpr (r.zero k)
    have f : z j = 0 := by simpa [bypass,d] using e
    rw [f,zero_mul]
  refine ⟨?_,rfl,r⟩
  change value _ _ _ _ (x.send j c.1 c.2.1) ≠ 0
  rw [a.toOwns.value,m,zero_add]
  exact fun j => one_ne_zero (v.symm.trans j)

end

/-! Projection of a completed variable into an arbitrary physical space. The private scalar channel remains separate from every real direction. -/
section
variable {V : Type} [AddCommGroup V] [Module F V]
  {U : Mem V} {u : V} {q : (Fin N → F) →ₗ[F] V}
  {p s : Fin N → ℤ} {h : Fin N} {L : Set (Fin N)} {w b : ℤ}

def Projects (x : Pool F) (U : Mem V) (j : ℕ) (v : Mem F) (u : V) :=
  ∀ f : V →ₗ[F] F, value x.t j x.o (f ∘ U) v = f u

structure Coordinates (x : Pool F) (U : Mem V) (j : ℕ) (q : (Fin N → F) →ₗ[F] V)
    (p s : Fin N → ℤ) (h : Fin N) (L : Set (Fin N)) (w b : ℤ) : Prop
    extends Band x j p s h L w b where
  exact : ∀ i : Fin N, i ∈ L → i ≠ h → p i = w → s i = b →
    ∃! k : Fin x.t, x.real j k.val ∧ x.pos k.val=i.val
  map : ∀ k < x.t, x.real j k → ∀ i : Fin N, x.pos k = i.val → U k = q (axis F i)

theorem Coordinates.hits (c : Coordinates x U j q p s h L w b)
    (f : V →ₗ[F] F) (i : Fin N) (m : i ∈ L ∧ i ≠ h ∧ p i = w ∧ s i = b) :
    x.pull j (f ∘ U) i.val = f (q (axis F i)) := by
  obtain ⟨k,a,u⟩ := c.exact i m.1 m.2.1 m.2.2.1 m.2.2.2
  rw [pull_eq,sum_eq_single_of_mem k (mem_univ _),ite_eq_left a,Function.comp_apply,
    c.map _ k.isLt a.1 i a.2]
  exact fun l _ e => ite_eq_right (fun t => e (u l t))

theorem Coordinates.dot (c : Coordinates x U j q p s h L w b)
    (f : V →ₗ[F] F) (r : ∀ i : Fin N, v i.val ≠ 0 → i ∈ L ∧ i ≠ h ∧ p i = w ∧ s i = b) :
    atN N (x.pull j (f ∘ U)) ⬝ᵥ atN N v = f (q (atN N v)) := by
  have e : atN N v = ∑ i : Fin N, v i.val • axis F i := by
    ext i
    exact (embed_at (f:=id) Function.injective_id (atN N v) i).symm
  conv_rhs => rw [e,map_sum,map_sum]
  apply sum_congr rfl
  intro i _
  rw [map_smul,map_smul,smul_eq_mul,mul_comm (v i.val)]
  by_cases a : v i.val = 0
  · simp [atN,a]
  exact congrArg (· * v i.val) (c.hits f i (r i a))

theorem Coordinates.projects (c : Coordinates x U j q p s h L w b)
    (r : ∀ i : Fin N, v i.val ≠ 0 → i ∈ L ∧ i ≠ h ∧ p i = w ∧ s i = b) (d : F) :
    Projects x U j (x.send j d v) (d • U j + q (atN N v)) := by
  intro f
  rw [c.toOwns.value,c.dot f r,map_add,map_smul,smul_eq_mul,mul_comm d,Function.comp_apply]

theorem Coordinates.result {P : Y → FamilyOut F (Fin N)} {r : Pick F (Bundle F Y)}
    (c : Coordinates x U j q p s h L w b) (e : Good x j P p s h L w b r) :
    Projects x U j r.1 (r.2.1 • U j + q (atN N r.2.2.1)) := by
  have a : r.1 = x.send j r.2.1 r.2.2.1 := congrArg Prod.fst e.1
  rw [a]
  exact c.projects e.2.support _

end

end Pool

end NR53.Substitute
