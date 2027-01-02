import NR53.ForceBasis
import NR53.Labels
import NR53.Relay
import NR53.GateCover
import NR53.GateProgram

/-! The selected contact columns generate every column even after a fixed linear extension by zeros or a change of signs. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Force
section
open Matrix Finset Elim
variable {F : Type} [Field F] [DecidableEq F] {n t : ℕ} {X : Grid F}

theorem in_basis {j : ℕ} (b : j < t) (s : denote n t X j = true) :
    ∃ k < (basisIds n t X).1, (basisIds n t X).2 k = j :=
  (enumerate_spec _ _).all _ b s

theorem generates (M : Submodule F (Fin n → F))
    (m : ∀ i : Fin t, denote n t X i.val = true → (block n t X).col i ∈ M)
    (j : Fin t) : (block n t X).col j ∈ M := by
  by_cases b : n ≤ t
  · obtain ⟨q,r⟩ := eliminate_spec (le_refl t) n X
    have s : Submodule.span F (Set.range (block n t X).col) ≤ M := by
      rw [q.span r (le_refl t)]
      apply Submodule.span_le.mpr
      rintro _ ⟨k,rfl⟩
      have u := (Finset.mem_filter.mp k.property).2
      exact m ⟨_,u⟩ ((denotes b u).mpr ⟨_,k.val.isLt,rfl⟩)
    exact s (Submodule.subset_span ⟨j,rfl⟩)
  exact m j (by simp [denote,b])

theorem generate_rows {J : Type} (M : Submodule F (J → F)) (v : Fin t → J → F)
    (h : ∀ j, (∀ i, v i j = 0) ∨
      ∃ a < n, ∃ c : F, ∀ i, v i j = c * X a i.val)
    (q : ∀ i : Fin t, (∃ k < (basisIds n t X).1, (basisIds n t X).2 k = i.val) →
      v i ∈ M) (i : Fin t) : v i ∈ M := by
  classical
  have z (j : J) : ∃ g : (Fin n → F) →ₗ[F] F,
      ∀ i : Fin t, g ((block n t X).col i) = v i j := by
    rcases h j with b|⟨a,u,c,d⟩
    · exact ⟨0,fun i => (b i).symm⟩
    · exact ⟨c • LinearMap.proj (⟨a,u⟩ : Fin n),fun i => (d i).symm⟩
  choose g e using z
  have a (i : Fin t) : (LinearMap.pi g) ((block n t X).col i) = v i :=
    funext fun j => e j i
  rw [← a i]
  apply generates (M.comap (LinearMap.pi g)) _ i
  intro l b
  rw [Submodule.mem_comap,a]
  exact q _ (in_basis l.isLt b)

/-! The original light prefix is followed by the retained heavy rows and then the retained heavy columns. Their maps and partial inverses use only individual addresses. -/
section
variable {q a b c : ℕ} {u v : Ids}

def splice (q a : ℕ) (u v : Ids) (i : ℕ) :=
  if i < q then i else if i < q+u.1 then q+u.2 (i-q)
  else q+a+v.2 (i-(q+u.1))

def expandId (c : ℕ) (u : Ids) (j : ℕ) :=
  if j < c then j else c+u.2 (j-c)

def contractId (c : ℕ) (u : Ids) (j : ℕ) :=
  if j < c then j else c+Refine.last u.2 u.1 (j-c)

theorem Records.extend (l : Records a u) (h : Records b v) (q : ℕ) :
    Records (q+a+b) (q+u.1+v.1,splice q a u v) := by
  constructor
  · intro i r
    dsimp only [splice] at r ⊢
    split_ifs
    · omega
    · have := l.1 (i-q) (by omega); omega
    · have := h.1 (i-(q+u.1)) (by omega); omega
  · intro i m j n e
    dsimp only [splice] at m n e
    split_ifs at e <;> try omega
    · have := l.2 (i-q) (by omega) (j-q) (by omega) (by omega)
      omega
    · have := l.1 (i-q) (by omega); omega
    · have := l.1 (j-q) (by omega); omega
    · have := h.2 (i-(q+u.1)) (by omega) (j-(q+u.1)) (by omega) (by omega)
      omega

theorem Records.contract (l : Records a u) {j : ℕ} (h : j < c+u.1) :
    contractId c u (expandId c u j) = j := by
  unfold contractId expandId
  by_cases z : j < c
  · simp [z]
  have p : j-c < u.1 := by omega
  obtain ⟨e,k⟩ := Refine.last_mem u.2 p
  have r := l.2 _ e _ p k
  rw [ite_eq_right z,ite_eq_right (by omega),Nat.add_sub_cancel_left,r]
  omega

theorem splice_zero (u v : Ids) (a : ℕ) {i : ℕ} (h : i < q) :
    splice q a u v i = i := by simp [splice,h]

theorem splice_left (q a : ℕ) (v : Ids) {i : ℕ} (h : i < u.1) :
    splice q a u v (q+i) = q+u.2 i := by
  simp [splice,h]

theorem splice_right (q a : ℕ) (u v : Ids) (i : ℕ) :
    splice q a u v (q+u.1+i) = q+a+v.2 i := by
  simp [splice,show ¬q+u.1+i<q by omega]

end

end

/-! View a successful principal support with one distinguished coordinate as a kernel-line test of the remaining minor. -/
section
open Matrix Finset Skew
variable {F I A : Type} [Field F] [Fintype I] [DecidableEq I]
  {B : Matrix I I F} {S : Set I} {i : I} {f : A → I} {Y : Set A}

def addAt (S : Set I) (i : I) : Option (↥S) → I
  | none => i
  | some j => j.val

omit [Fintype I] [DecidableEq I] in
theorem image_at (S : Set I) (i : I) : Set.range (addAt S i) = insert i S := by
  ext x
  constructor
  · rintro ⟨(_|j),rfl⟩
    · exact Or.inl rfl
    · exact Or.inr j.property
  · rintro (rfl|l)
    · exact ⟨none,rfl⟩
    · exact ⟨some ⟨x,l⟩,rfl⟩

omit [Fintype I] [DecidableEq I] in
theorem new_iff : Function.Injective (addAt S i) ↔ i ∉ S := by
  constructor
  · intro h e
    have : none = some (⟨i,e⟩ : S) := h rfl
    cases this
  · rintro h (_|j) (_|k) e
    · rfl
    · exact (h ((show i = k.val from e).symm ▸ k.property)).elim
    · exact (h ((show j.val = i from e) ▸ j.property)).elim
    · exact congrArg some (Subtype.ext e)

omit [DecidableEq I] in
theorem submatrix_at (a : Alt B) (S : Set I) (i : I) :
    B.submatrix (addAt S i) (addAt S i) =
      border (B.submatrix (Subtype.val : S → I) Subtype.val) (B i ∘ Subtype.val) := by
  ext (_|j) (_|k)
  · exact a.diagonal i
  · rfl
  · exact a.entry j.val i
  · rfl

theorem test_at [Fintype (↥S)] (a : Alt B) (i : I) :
    i ∉ S ∧ NonsingularOn B (insert i S) ↔
      ∃ x, KernelLine (B.submatrix (Subtype.val : S → I) Subtype.val) x ∧
        B i ⬝ᵥ embed Subtype.val x ≠ 0 := by
  have p := range_regular B (addAt S i)
  rw [new_iff,image_at,submatrix_at a,border_iff (a.pull _)] at p
  simp only [dot_embed]
  exact p.symm

theorem exchange (a : Alt B) (h : i ∉ S) (m : NonsingularOn B (insert i S))
    (l : B i ∈ Submodule.span F ((fun j => B (f j)) '' Y)) :
    ∃ j ∈ Y, f j ∉ S ∧ NonsingularOn B (insert (f j) S) := by
  classical
  obtain ⟨x,u,r⟩ := (test_at (S:=S) a _).mp ⟨h,m⟩
  let φ := dotProductEquiv F I (embed Subtype.val x)
  by_contra! t
  have k : Submodule.span F ((fun j => B (f j)) '' Y) ≤ LinearMap.ker φ :=
    Submodule.span_le.mpr (by
      rintro _ ⟨j,p,rfl⟩
      change embed Subtype.val x ⬝ᵥ B (f j) = 0
      rw [dotProduct_comm]
      by_contra g
      obtain ⟨v,w⟩ := (test_at (S:=S) a _).mpr ⟨x,u,g⟩
      exact t _ p v w)
  apply r
  rw [dotProduct_comm]
  exact k l

end

/-! A member of a regular choice may be exchanged for a representative with the identical selector label. The fixed gates and all other choices stay in place. -/
section
open Matrix Finset Skew Skew.Fan Rack Ordinary

section
variable {F I A H P : Type} [Field F]
  {B : Matrix (Bool ⊕ I) (Bool ⊕ I) F} {ρ : Bool → Bool}
  {Q : Set Bool} {X : Set I}
variable {d : Fan I A H} {f : P × Bool → I} {L : Set P} {C : Set A}

section
variable {i j : A} {Y : Set A}

section

def change (C : Set A) (i j : A) := insert j (C \ {i})

theorem allowed_change (q : Arraying.allowed d C) (u : i ∈ C) (v : d.side j = d.side i) :
    Arraying.allowed d (change C i j) := by
  have b : d.side '' change C i j = d.side '' C := by
    rw [change,Set.image_insert_eq,v]
    conv_rhs => rw [← Set.insert_sdiff_self_of_mem u,Set.image_insert_eq]
  refine ⟨?_,fun k => by rw [b]; exact q.2 k⟩
  rintro p (rfl|⟨a,z⟩) r (rfl|⟨t,s⟩) e
  · rfl
  · exact (s (q.1 t u (e.symm.trans v))).elim
  · exact (z (q.1 a u (e.trans v))).elim
  · exact q.1 a t e

theorem actual_add (d : Fan I A H) (f : P × Bool → I) (L : Set P) (C : Set A) (i : A) :
    actual (support d f L (insert i C)) =
      insert (Sum.inr (d.pos i)) (actual (support d f L C)) := by
  ext (b|x)
  · simp [actual]
  · simp [support,actual,Set.image_insert_eq]

def Sufficient (B : Matrix (Bool ⊕ I) (Bool ⊕ I) F) (d : Fan I A H) (Y : Set A) :=
  ∀ i, B (.inr (d.pos i)) ∈ Submodule.span F
    ((fun j => B (.inr (d.pos j))) '' {j | j ∈ Y ∧ d.side j = d.side i})

variable [Fintype I] [DecidableEq I]

theorem Valid.swap (m : Valid B d f L C) (alt : Alt B) (t : ∀ j k, d.pos j ≠ f k)
    (s : Sufficient B d Y) (v : i ∈ C) :
    ∃ j ∈ Y, d.side j = d.side i ∧ Valid B d f L (change C i j) := by
  have q := m.2
  rw [← Set.insert_sdiff_self_of_mem v,actual_add] at q
  have e : Sum.inr (d.pos i) ∉ actual (support d f L (C \ {i})) := by
    rintro (⟨b,_,w⟩|⟨j,g,w⟩)
    · exact t _ b w.symm
    · exact g.2 (d.inj w)
  obtain ⟨j,⟨b,c⟩,_,h⟩ := exchange (f:=fun j => Sum.inr (d.pos j)) alt e q (s i)
  exact ⟨j,b,c,allowed_change m.1 v c,by rw [change,actual_add]; exact h⟩

end

/-! Replacing omitted rows in one regular witness terminates. Even empty selector classes can be dropped. -/
section
open scoped Classical
variable [Fintype I] [DecidableEq I] [Fintype A]
namespace Sufficient
variable (s : Sufficient B d Y) (alt : Alt B) (t : ∀ j k, d.pos j ≠ f k)

include s alt t

omit [Fintype A] in
theorem thin [Fintype A] {C : Set A} (q : Valid B d f L C) :
    ∃ D ⊆ Y, d.side '' D = d.side '' C ∧ Valid B d f L D := by
  by_cases u : C ⊆ Y
  · exact ⟨C,u,rfl,q⟩
  obtain ⟨i,h,e⟩ := Set.not_subset.mp u
  obtain ⟨j,g,v,m⟩ := q.swap alt t s h
  obtain ⟨D,r,w,b⟩ := thin m
  refine ⟨D,r,?_,b⟩
  rw [w,change,Set.image_insert_eq,v]
  conv_rhs => rw [← Set.insert_sdiff_self_of_mem h,Set.image_insert_eq]
termination_by (C \ Y).toFinset.card
decreasing_by
  apply Finset.card_lt_card
  simp only [Finset.ssubset_def]
  constructor
  · intro a ha
    have ha' := Set.mem_toFinset.mp ha
    apply Set.mem_toFinset.mpr
    clear ha
    rcases ha' with ⟨rfl|p,q⟩
    · contradiction
    exact ⟨p.1,q⟩
  · intro w
    have k := Set.mem_toFinset.mp (w (x:=i) (Set.mem_toFinset.mpr ⟨h,e⟩))
    simp [change,show i ≠ j by rintro rfl; contradiction] at k

theorem exists_iff :
    (∃ L C, Valid B d f L C) ↔ ∃ L C, C ⊆ Y ∧ Valid B d f L C := by
  constructor
  · rintro ⟨L,C,m⟩
    obtain ⟨D,r,_,b⟩ := s.thin alt t m
    exact ⟨L,D,r,b⟩
  · rintro ⟨L,C,_,b⟩
    exact ⟨L,C,b⟩

end Sufficient
end

end

/-! Taking a subfan and lifting the result back to original candidate numbers. -/
section
variable {J : Type} {e : J ↪ A}

def subfan (d : Fan I A H) (e : J ↪ A) : Fan I J H :=
  ⟨d.pos ∘ e,d.inj.comp e.injective,d.side ∘ e,d.row ∘ e⟩

theorem sub_allowed (Z : Set J) :
    Arraying.allowed (subfan d e) Z ↔ Arraying.allowed d (e '' Z) := by
  have h : (subfan d e).side '' Z = d.side '' (e '' Z) := by
    rw [Set.image_image]; rfl
  unfold Arraying.allowed
  rw [h]
  apply and_congr_left
  intro _
  constructor
  · rintro r a ⟨i,x,rfl⟩ b ⟨j,y,rfl⟩ u
    exact congrArg e (r x y u)
  · intro a i u j v p
    exact e.injective (a ⟨i,u,rfl⟩ ⟨j,v,rfl⟩ p)

theorem sub_support (Z : Set J) : support (subfan d e) f L Z = support d f L (e '' Z) := by
  rw [support,support,Set.image_image]
  rfl

variable [Fintype I] [DecidableEq I]

structure Keeps (d : Fan I A H) (f : P × Bool → I) (g : Bool ⊕ I → Bool ⊕ I) : Prop where
  gates : ∀ i, g (.inl i) = .inl i
  direct : ∀ i, g (.inr (f i)) = .inr (f i)
  axes : ∀ i, g (.inr (d.pos i)) = .inr (d.pos i)

variable {g : Bool ⊕ I → Bool ⊕ I}

theorem sub_valid (h : Keeps (subfan d e) f g) (Z : Set J) :
    Valid (B.submatrix g g) (subfan d e) f L Z ↔ Valid B d f L (e '' Z) := by
  classical
  let S := actual (support (subfan d e) f L Z)
  have m : ∀ i ∈ S, g i = i := by
    rintro (b|_) u
    · exact h.gates _
    rcases u with ⟨i,_,rfl⟩|⟨i,_,rfl⟩
    · exact h.direct _
    · exact h.axes _
  have j (B : Matrix (Bool ⊕ I) (Bool ⊕ I) F) :
      NonsingularOn B S ↔ Regular (B.submatrix (Subtype.val : S → Bool ⊕ I) Subtype.val) := by
    have a : Set.range (Subtype.val : S → Bool ⊕ I) = S := by ext; simp
    rw [range_regular,a]
    exact (and_iff_right Subtype.val_injective).symm
  unfold Valid
  rw [sub_allowed,← sub_support]
  refine and_congr_right fun _ => ?_
  rw [j,j]
  have eq : g ∘ (Subtype.val : S → Bool ⊕ I) = Subtype.val :=
    funext fun i => m _ i.property
  rw [Matrix.submatrix_submatrix,eq]

end

end

/-! P.13. Separate heavy tails on both sides of a rectangle. The two light prefixes include terminal slots and the fixed pivot. The input may use sparse rows with default zero. -/
section

abbrev Heavy (F : Type) := (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ × ℕ) × Grid F ×
  Mem (ℕ × Bool × ℕ) × Mem ℕ × Mem (Bool × ℕ)

namespace Heavy
variable {F : Type} [Field F]
variable (x : Heavy F)
def a := x.1.1
def b := x.1.2
def c := x.2.1.1
def d := x.2.1.2
def q := x.2.2.1.1
def h := x.2.2.1.2.1
def p := x.2.2.1.2.2
def data := x.2.2.2.1
def count := x.q+x.a+x.b
def base : Panel F := ((x.count,x.h,x.p),(x.c+x.a,x.d+x.b),x.2.2.2)

def rows := rectangle x.d x.a (fun j i => x.data (x.c+i) j)
def cols := rectangle x.c x.b (fun i j => x.data i (x.d+j))

def selected [DecidableEq F] : Ids × Ids :=
  (basisIds x.d x.a x.rows,basisIds x.c x.b x.cols)

variable (y : Ids × Ids)

def nr := x.q+y.1.1+y.2.1
def toOld := splice x.q x.a y.1 y.2
def update (i : ℕ) : ℕ × Bool × ℕ :=
  if i < x.q then x.base.shared i else
  let s := (x.base.shared (x.toOld y i)).2.2
  if i < x.q+y.1.1 then (x.c+(i-x.q),true,s) else
    (x.d+(i-(x.q+y.1.1)),false,s)

def tiny : Panel F :=
  ((x.nr y,x.h,x.p),(x.c+y.1.1,x.d+y.2.1),
     rectangle (x.c+y.1.1) (x.d+y.2.1)
       (fun i j => x.data (expandId x.c y.1 i) (expandId x.d y.2 j)),
     tab (0,false,0) (x.nr y) (x.update y),x.base.ordinary,x.base.gates)

structure Ranges (x : Heavy F) (y : Ids × Ids) : Prop where
  left : Records x.a y.1
  right : Records x.b y.2

theorem ranges [DecidableEq F] : Ranges x x.selected :=
  ⟨original _ _ _,original _ _ _⟩

variable {x y}
namespace Ranges
variable (r : Ranges x y)

include r
omit [Field F] in
theorem valid : Records x.count (x.nr y,x.toOld y) :=
  r.left.extend r.right x.q

def embed : Fin (x.nr y) ↪ Fin x.count where
  toFun i := ⟨x.toOld y i.val,r.valid.1 _ i.isLt⟩
  inj' := fun i j e => Fin.ext (r.valid.2 _ i.isLt _ j.isLt (congrArg Fin.val e))

omit [Field F] in
theorem light (i : ℕ) (l : i < x.q) :
    (r.embed ⟨i,l.trans_le (by unfold nr; omega)⟩).val = i :=
  splice_zero y.1 y.2 _ l

omit [Field F] in
theorem leftAt (i : ℕ) (l : i < y.1.1) :
    (r.embed ⟨x.q+i,by unfold nr; omega⟩).val = x.q+y.1.2 i :=
  splice_left _ _ _ l

omit [Field F] in
theorem rightAt (i : ℕ) (l : i < y.2.1) :
    (r.embed ⟨x.q+y.1.1+i,by unfold nr; omega⟩).val = x.q+x.a+y.2.2 i :=
  splice_right _ _ _ _ _

end Ranges

end Heavy

end

end

end NR53.Force
