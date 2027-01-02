import NR53.BandsWalk
import NR53.BisectCost

/-! An old branch is addressed by the depth down from the top and a single pivot read from the saved stack. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys.BranchOrder
open Finset Front Bands Packing
variable {F : Type} [Field F] {n m d t r s b : ℕ}
  {γ : Fin n → Bool} {h : Fin n → Pile F} {L : Set (Fin n)}
  {i j k : Fin n} {x : Cabinet F} {I : Type*} {T : I → ℝ}

section

abbrev Path (F : Type) := ℕ × Pile F

def height (z : Path F) := z.2.2.1

def label (z : Path F) (d : ℕ) :=
  if d = 0 then z.1 else (z.2.2.2 (height z - d)).2.1

def together (y z : Path F) (d : ℕ) :=
  d ≤ height y ∧ d ≤ height z ∧ label y d = label z d

variable {u v z : Path F}

theorem label_pop (r : (Pile.top (h i)).2.1 = k.val) (j : Fin n) (d : ℕ) :
    label (j.val,h i) (d+1) = label (k.val,lower h i) d := by
  cases d with
  | zero => exact r
  | succ d =>
    simp only [label,height,lower,Pile.pop,Nat.succ_ne_zero,↓reduceIte]
    rw [Nat.sub_sub,Nat.add_comm 1]

theorem swap (e : together u v d) : together v u d := ⟨e.2.1,e.1,e.2.2.symm⟩

theorem link (e : together u v d) (g : together v z d) : together u z d :=
  ⟨e.1,g.2.1,e.2.2.trans g.2.2⟩

theorem witness (a : Bands.Tree γ h L j) (y : i ∈ L) (e : d ≤ (h i).2.1) :
    ∃ k ∈ L, k.val = label (j.val,h i) d ∧
      ∀ t ≤ d, together (j.val,h i) (j.val,h k) t := by
  induction d generalizing h L j with
  | zero =>
    refine ⟨j,a.here,rfl,fun t s => ?_⟩
    rw [show t = 0 by omega];exact ⟨Nat.zero_le _,Nat.zero_le _,rfl⟩
  | succ d ih =>
    cases a with
    | flat u s q => rw [q i y] at e;omega
    | more u s q r v g =>
      let p : Fin n := ⟨_,r i y⟩
      have b : i ∈ childAt h L p := ⟨y,rfl⟩
      have f : d ≤ (lower h i).2.1 := by change d ≤ (h i).2.1 - 1;omega
      obtain ⟨k,w,c,l⟩ := ih (v p ⟨i,b⟩) b f
      refine ⟨k,w.1,c.trans (label_pop b.2 j d).symm,?_⟩
      rintro (_|t) ht
      · exact ⟨Nat.zero_le _,Nat.zero_le _,rfl⟩
      have o := l t (Nat.le_of_succ_le_succ ht)
      have z : t ≤ (h k).2.1 - 1 := o.2.1
      have := q k w.1
      exact ⟨ht.trans e,show t+1 ≤ (h k).2.1 by omega,by
        rw [label_pop b.2,label_pop w.2];exact o.2.2⟩

end

/-! Two valid paths with the same pivot at a fixed depth have the entire prefix in common. A repeated pivot at different depths causes no ambiguity. -/
section
variable {u v z : Path F}

def path (x : Cabinet F) (i : Fin n) : Path F :=
  ((currentPin n x i).val,piles n x i)

theorem ancestor (a : Bands.Ordered n x) (y : d ≤ height (path x i)) :
    ∃ k : Fin n, k.val = label (path x i) d ∧ ∀ t ≤ d, together (path x i) (path x k) t := by
  obtain ⟨k,p,q,w⟩ := witness (a i) (i:=i) rfl (d:=d) y
  change currentPin n x k = currentPin n x i at p
  refine ⟨k,q,fun t h => ?_⟩
  unfold path
  rw [p];exact w t h

def Coherent (u v : Path F) := ∀ d, together u v d → ∀ t ≤ d, together u v t

theorem coherent (a : Bands.Ordered n x) (i j : Fin n) : Coherent (path x i) (path x j) := by
  intro d e t q
  obtain ⟨k,r,b⟩ := ancestor a e.1
  obtain ⟨l,y,c⟩ := ancestor a e.2.1
  have z : k = l := Fin.ext (r.trans (e.2.2.trans y.symm))
  subst l
  exact link (b t q) (swap (c t q))

def test (u v : Path F) (d : ℕ) := !(decide (d ≤ height u) &&
    decide (d ≤ height v) && decide (label u d = label v d))

theorem test_spec : test u v d = false ↔ together u v d := by
  simp [test,together,and_assoc]

def reach (u v : Path F) := Bisect.boundary (test u v) (height u + 1)

theorem reach_spec (e : Coherent u v) : d < reach u v ↔ together u v d := by
  have z : test u v (height u+1) = true := by simp [test]
  obtain ⟨_,a,b⟩ := Bisect.spec z
  change test u v (reach u v) = true at a
  change 0 < reach u v → test u v (reach u v - 1) = false at b
  constructor
  · intro h
    exact e _ (test_spec.mp (b (by omega))) _ (by omega)
  intro h
  by_contra g
  have t := test_spec.mpr (e d h (reach u v) (le_of_not_gt g))
  simp [a] at t

theorem reach_le (u v : Path F) : reach u v ≤ height u + 1 :=
  (Bisect.spec (f:=test u v) (n:=height u+1) (by simp [test])).1

/-! Assign each axis to a row with a longest common prefix. An empty row side is allowed. -/
section
variable [DecidableEq F]

section

abbrev Chart (F : Type) := (ℕ × ℕ) × Mem ℕ × Mem (Pile F)
abbrev Place := ℕ × ℕ

def chart (n : ℕ) (x : Cabinet F) : Chart F :=
  ((n,x.1.1.1.1.1.2),x.1.1.1.1.2.1,x.2)

def readPath (a : Chart F) (i : ℕ) : Path F :=
  (if a.2.1 i < a.1.1 then a.2.1 i else i,a.2.2 i)

theorem read_path (x : Cabinet F) (i : Fin n) : readPath (chart n x) i.val = path x i := by
  unfold readPath chart path currentPin
  dsimp only
  split <;> rfl

def distances (a : Chart F) (i : ℕ) : Mem ℕ :=
  tab 0 a.1.2 fun j => reach (readPath a i) (readPath a j)

def lead (m : ℕ) (f : Mem ℕ) := largest (fun _ => true) (fun i => (f i : ℤ)) m

def attach (m : ℕ) (f : Mem ℕ) : Place := (lead m f,f (lead m f))

def place (a : Chart F) (i : ℕ) := attach a.1.2 (distances a i)

variable {a : Chart F}

theorem lead_lt (e : 0 < m) (f : Mem ℕ) : lead m f < m := by
  unfold lead
  rcases largest_bound (fun _ => true) (fun i => (f i : ℤ)) m with h|h
  · exact h
  rwa [h]

theorem head_lt (e : 0 < a.1.2) (i : ℕ) : (place a i).1 < a.1.2 := lead_lt e _

theorem head_le (a : Chart F) (i : ℕ) : (place a i).1 ≤ a.1.2 := by
  rcases Nat.eq_zero_or_pos a.1.2 with e|e
  · simp [place,attach,lead,e,largest,scan]
  exact (head_lt e i).le

theorem longest (a : Chart F) (i : ℕ) (h : r < a.1.2) :
    reach (readPath a i) (readPath a r) ≤ (place a i).2 := by
  have d : distances a i r ≤ (place a i).2 := Nat.cast_le (α:=ℤ) |>.mp
    (largest_spec (fun _ => true) (fun j => (distances a i j : ℤ)) _ _ h rfl).2
  rw [distances,tab_in _ _ h] at d
  exact d

theorem head_value (h : 0 < a.1.2) (i : ℕ) :
    (place a i).2 = reach (readPath a i) (readPath a (place a i).1) := by
  change distances a i (place a i).1 = _
  exact tab_in _ _ (head_lt h i)

theorem length_le (a : Chart F) (i : ℕ) :
    (place a i).2 ≤ height (readPath a i)+1 := by
  rcases Nat.eq_zero_or_pos a.1.2 with e|e
  · simp [place,attach,distances,e]
  rw [head_value e]
  exact reach_le ..

end

/-! Within one row bucket, a branch containing a row appears as a suffix, regardless of ties in the maximizing row. -/
section
variable {A : I → Chart F} {a : Chart F} {D R : I → ℕ}

def Stem (x : Cabinet F) (L : Set (Fin n)) (d : ℕ) (k : Fin n) :=
  ∀ i, i ∈ L ↔ d ≤ height (path x i) ∧ label (path x i) d = k.val

theorem common (u : Stem x L d k) (e : i ∈ L) (f : j ∈ L) :
    together (path x i) (path x j) d :=
  ⟨((u i).mp e).1,((u j).mp f).1,((u i).mp e).2.trans ((u j).mp f).2.symm⟩

theorem member (u : Stem x L d k) (e : i ∈ L) (q : together (path x i) (path x j) d) :
    j ∈ L :=
  (u j).mpr ⟨q.2.1,q.2.2.symm.trans ((u i).mp e).2⟩

def seat (x : Cabinet F) (i : Fin n) := place (chart n x) i.val

theorem seated (a : Bands.Ordered n x) (s : Stem x L d k)
    (u : i ∈ L) (y : j ∈ L) (b : j.val < x.1.1.1.1.1.2) : d < (seat x i).2 := by
  have h := longest (chart n x) i.val (r:=j.val) b
  rw [read_path,read_path] at h
  exact ((reach_spec (coherent a i j)).mpr (common s u y)).trans_le h

theorem follows (a : Bands.Ordered n x) (s : Stem x L d k) (e : x.1.1.1.1.1.2 ≤ n)
    (z : ∃ r ∈ L, r.val < x.1.1.1.1.1.2)
    (u : i ∈ L) (y : (seat x i).1 = (seat x j).1)
    (b : (seat x i).2 ≤ (seat x j).2) : j ∈ L := by
  obtain ⟨l,g,h⟩ := z
  have p : 0 < (chart n x).1.2 := Nat.zero_lt_of_lt h
  have v := seated a s u g h
  let r : Fin n := ⟨(seat x i).1,(head_lt p _).trans_le e⟩
  have q (w : Fin n) (t : (seat x w).1 = r.val) (f : d < (seat x w).2) :
      together (path x w) (path x r) d := by
    apply (reach_spec (coherent a w r)).mp
    rw [← read_path,← read_path,← t]
    rw [seat,head_value p] at f
    exact f
  exact member s u (link (q i rfl v) (swap (q j y.symm (v.trans_le b))))

end

end

end

end NR53.Phys.BranchOrder
