import NR53.TestPair
import NR53.ScanIds
import NR15.Run.Compile

/-! Push coordinates along a many-to-one labelling. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier
open NR53 Matrix Finset
variable {F J I : Type} [Field F] [Fintype J] [DecidableEq I] {tag : J → I}

def gather (F : Type) [Field F] (tag : J → I) : (J → F) →ₗ[F] (I → F) where
  toFun x := ∑ i, x i • Pi.single (tag i) (1:F)
  map_add' x y := by simp only [Pi.add_apply,add_smul,sum_add_distrib]
  map_smul' a x := by simp only [Pi.smul_apply,RingHom.id_apply,smul_sum,smul_smul,smul_eq_mul]

theorem gather_at (tag : J → I) (x : J → F) (i : I) :
    gather F tag x i = ∑ j, if tag j = i then x j else 0 := by
  simp [gather,Finset.sum_apply,Pi.single_apply,eq_comm]

@[simp] theorem gather_single [DecidableEq J] (tag : J → I) (i : J) :
    gather F tag (Pi.single i 1) = Pi.single (tag i) 1 := by
  simp [gather,Pi.single_apply]

theorem gather_tag (h : Function.Injective tag) (x : J → F) (i : J) :
    gather F tag x (tag i) = x i := by
  rw [gather_at,sum_eq_single i (fun j _ e => ite_eq_right (h.ne e)) (by simp),ite_eq_left rfl]

theorem gather_miss {i : I} (h : i ∉ Set.range tag) (x : J → F) :
    gather F tag x i = 0 := by
  rw [gather_at]
  exact sum_eq_zero fun j _ => ite_eq_right fun e => h ⟨j,e⟩

theorem gather_pull (h : Function.Injective tag) (x : I → F)
    (p : ∀ i ∉ Set.range tag, x i = 0) : gather F tag (x ∘ tag) = x := by
  funext i
  by_cases m : i ∈ Set.range tag
  · obtain ⟨j,rfl⟩ := m
    exact gather_tag h _ j
  exact (gather_miss m _).trans (p i m).symm

theorem dot_gather [Fintype I] (tag : J → I) (y : I → F) (x : J → F) :
    y ⬝ᵥ gather F tag x = y ∘ tag ⬝ᵥ x := by
  change y ⬝ᵥ (∑ i, x i • (Pi.single (tag i) 1 : I → F)) = _
  simp only [dotProduct_sum,dotProduct_smul,dotProduct_single,mul_one,smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

end NR15.Tier
/-! Stable classification by component. The two scans separate
basic and nonbasic pairs in every component at once. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Gather
open NR53 Finset
variable {F : Type} [Field F] [DecidableEq F]

def init : Mem Ids := fun _ => (0,fun _ => 0)
def add (v : Mem Ids) (k i : ℕ) := store v k (pushId i (v k))
def collect (n : ℕ) (o : ℕ → ℕ) (f : ℕ → Bool) :=
  scan init (fun i v => if f i then add v (o i) i else v) n

theorem at_index (n : ℕ) (o : ℕ → ℕ) (f : ℕ → Bool) (k : ℕ) :
    collect n o f k = enumerate (fun i => f i && decide (o i = k)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let p := fun i => f i && decide (o i = k)
    change (if f n then add (collect n o f) (o n) n else collect n o f) k =
      (if p n then pushId n (enumerate p n) else enumerate p n)
    have a : collect n o f k = enumerate p n := ih
    by_cases e : o n = k
    · cases b : f n <;> simp [add,e,b,p,ih]
    cases b : f n <;> simp [add,e,b,p,store_other _ _ (Ne.symm e),ih]

theorem listed (n : ℕ) (o : ℕ → ℕ) (f : ℕ → Bool) (k : ℕ) :
    Lists (fun i => f i && decide (o i = k)) n (collect n o f k) := by
  rw [at_index]; exact enumerate_spec _ _

theorem pay {X : Type} {I : Type*} {n : X → ℕ} {o : X × ℕ → ℕ} {f : X × ℕ → Bool}
    (hn : Fixed F n) (ho : Fixed F o) (hf : Fixed F f) (x : I → X)
    {T : I → ℝ} (b : Budget T) (l : ∀ i, (n (x i):ℝ) ≤ T i) :
    Paid F x (fun i => collect (n (x i)) (fun j => o (x i,j)) (fun j => f (x i,j))) T := by
  let v := Fixed.var (F:=F) (X:=(X × ℕ) × Mem Ids)
  have k := v.fst.seq ho
  have a := v.snd.get k
  exact hn.payScan (((Fixed.num 0).pair (Fixed.num 0).empty).empty)
    ((v.fst.seq hf).branch (v.snd.put k
      ((a.fst.inc (.num 1)).pair (a.snd.put a.fst v.fst.snd))) v.snd) x b l

abbrev Split := Ids × Ids
def split (n : ℕ) (o : ℕ → ℕ) (f : ℕ → Bool) (k : ℕ) : Split :=
  (collect n o f k,collect n o (fun i => !(f i)) k)

def size (d : Split) := d.1.1 + d.2.1
def major (d : Split) (i : ℕ) := decide (i < d.1.1)
def index (d : Split) (i : ℕ) := if i < d.1.1 then d.1.2 i else d.2.2 (i-d.1.1)
def id (d : Split) := tab 0 (size d) (index d)
def seed (d : Split) := tab false (size d) (major d)

structure Valid (d : Split) (n : ℕ) (o : ℕ → ℕ) (f : ℕ → Bool) (k : ℕ) : Prop where
  black : Lists (fun i => f i && decide (o i = k)) n d.1
  white : Lists (fun i => !(f i) && decide (o i = k)) n d.2

theorem valid (n : ℕ) (o : ℕ → ℕ) (f : ℕ → Bool) (k : ℕ) : Valid (split n o f k) n o f k :=
  ⟨listed ..,listed ..⟩

variable {d : Split} {n k : ℕ} {o : ℕ → ℕ} {f : ℕ → Bool}
namespace Valid
variable (v : Valid d n o f k)
include v

theorem at_pos (i : Fin (size d)) :
    index d i.val < n ∧ o (index d i.val) = k ∧ (f (index d i.val) = true ↔ i.val < d.1.1) := by
  unfold index
  split
  next h =>
    have b := v.black.valid _ h
    simp only [Bool.and_eq_true,decide_eq_true_eq] at b
    exact ⟨b.1,b.2.2,iff_of_true b.2.1 h⟩
  next h =>
    have m := i.isLt
    unfold size at m
    have b := v.white.valid (i.val-d.1.1) (by omega)
    simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at b
    exact ⟨b.1,b.2.2,iff_of_false (by rw [b.2.1];decide) h⟩

theorem exists_at (i : Fin n) (l : o i.val = k) : ∃ j : Fin (size d), index d j.val = i.val := by
  cases m : f i.val
  · obtain ⟨y,r,w⟩ := v.white.all _ i.isLt (by simp [m,l])
    refine ⟨⟨d.1.1+y,by unfold size;omega⟩,?_⟩
    simp [index,w]
  obtain ⟨y,r,w⟩ := v.black.all _ i.isLt (by simp [m,l])
  exact ⟨⟨y,by unfold size;omega⟩,by simp [index,r,w]⟩

theorem inj (i j : Fin (size d)) (h : index d i.val = index d j.val) : i = j := by
  have e := (v.at_pos i).2.2
  rw [h,(v.at_pos j).2.2] at e
  by_cases m : i.val < d.1.1
  · have r := e.mpr m
    rw [index,index,ite_eq_left m,ite_eq_left r] at h
    exact Fin.ext (v.black.inject _ m _ r h)
  have r := mt e.mp m
  rw [index,index,ite_eq_right m,ite_eq_right r] at h
  have a := i.isLt
  have b := j.isLt
  unfold size at a b
  have t := v.white.inject (i.val-d.1.1) (by omega) (j.val-d.1.1) (by omega) h
  exact Fin.ext (by omega)

def embed (v : Valid d n o f k) : Fin (size d) ↪ Fin n :=
  ⟨fun i => ⟨index d i.val,(v.at_pos i).1⟩,fun i j e => v.inj i j (congrArg Fin.val e)⟩

theorem owner (i : Fin (size d)) : o (v.embed i).val = k := (v.at_pos i).2.1

theorem onto (i : Fin n) : i ∈ Set.range v.embed ↔ o i.val = k := by
  constructor
  · rintro ⟨j,rfl⟩; exact v.owner _
  intro m
  obtain ⟨j,b⟩ := v.exists_at i m
  exact ⟨j,Fin.ext b⟩

end Valid
end NR15.Tier.Gather
