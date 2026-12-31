import NR53.BucketKeep
import NR53.StrandKeep
import NR53.ArrivalSort

/-! One slot write appends to one bucket, saves a position pair and
stores one strand handle. The initial state and both kinds of updates
use this same operation. -/
set_option autoImplicit false
namespace NR53.Ordinary.HI
open UMP.HI UMP.HI.Config
variable {V F : Type} [DecidableEq V] {c : Config V} {s : UMP.HI.State V F}
  {e : V → ℕ} {v : VL V} {f : V → Strand} {x y : V} {p : List V} {k : ℕ}

section

abbrev Shelves := Mem Ids × Mem Seat × Mem Strand

def saveSlot (a : Shelves) (i : ℕ) (d : Strand) : Shelves :=
  let k := d.2.1 / 2
  (store a.1 k (Tape.push (a.1 k) i),
    store a.2.1 i (k,(a.1 k).1),store a.2.2 i d)

structure Contains (e : V → ℕ) (v : VL V) (f : V → Strand) (a : Shelves) : Prop where
  arrays : ∀ k, a.1 k = Tape.raw e (v.bucket k)
  index : ∀ k x, x ∈ v.bucket k → a.2.1 (e x) = (k,(v.bucket k).idxOf x)
  info : ∀ k x, x ∈ v.bucket k → a.2.2 (e x) = f x

variable {a : Shelves} {h : V → ℕ}

theorem Contains.push (q : Contains e v f a) (inj : Function.Injective e)
    (fresh : ∀ j, x ∉ v.bucket j) (eq : (f x).2.1 / 2 = h x) :
    Contains e (v.push [x] h) f (saveSlot a (e x) (f x)) := by
  constructor
  · intro k
    by_cases b : k = h x
    · subst k
      simp only [saveSlot,eq,store_same,q.arrays,Tape.push_raw]
      simp [VL.push]
    · simp only [saveSlot,eq,store_other _ _ b,q.arrays]
      simp [VL.push,Ne.symm b]
  · intro k y m
    simp only [VL.push,List.mem_append,List.mem_filter,List.mem_singleton,beq_iff_eq] at m
    rcases m with old|⟨rfl,rfl⟩
    · have ne : y ≠ x := fun e => fresh k (e ▸ old)
      simp only [saveSlot,store_other _ _ (inj.ne ne),q.index k _ old,VL.push,
        List.idxOf_append_of_mem old]
    · simp only [saveSlot,eq,store_same,q.arrays,VL.push,
        List.idxOf_append_of_notMem (fresh _)]
      simp [Tape.raw]
  · intro k y m
    simp only [VL.push,List.mem_append,List.mem_filter,List.mem_singleton,beq_iff_eq] at m
    rcases m with old|⟨rfl,rfl⟩
    · have ne : y ≠ x := fun e => fresh k (e ▸ old)
      simp only [saveSlot,store_other _ _ (inj.ne ne),q.info k _ old]
    · exact store_same _ _ _

end

/-! Appending an ordered batch preserves all earlier positions.
The one-based retiring tag suppresses at most one write. -/
section
variable {a : Shelves} {h : V → ℕ} {j : ℕ} {g : ℕ → Strand}

section

def saveAll (a : Shelves) (p : Ids) (j : ℕ) (g : ℕ → Strand) : Shelves :=
  Tape.fold (fun b i => if drops j i then b else saveSlot b i (g i)) a p

theorem Contains.relate {f' : V → Strand} (u : Contains e v f a)
    (same : ∀ k x, x ∈ v.bucket k → f x = f' x) : Contains e v f' a :=
  ⟨u.arrays,u.index,fun k x m => (u.info k x m).trans (same k x m)⟩

omit [DecidableEq V] in
theorem push_twice (v : VL V) (p q : List V) (h : V → ℕ) :
    v.push (p ++ q) h = (v.push p h).push q h := by
  simp [VL.push,List.filter_append]

omit [DecidableEq V] in
theorem push_nil (v : VL V) (h : V → ℕ) : v.push [] h = v := by
  cases v; simp [VL.push]

def accepted (e : V → ℕ) (j : ℕ) (p : List V) :=
  p.filter fun i => !drops j (e i)

theorem Contains.many (u : Contains e v f a) (inj : Function.Injective e)
    (nd : p.Nodup) (fresh : ∀ i ∈ p, ∀ k, i ∉ v.bucket k)
    (info : ∀ i ∈ p, g (e i) = f i) (lev : ∀ i ∈ p, (f i).2.1 / 2 = h i) :
    Contains e (v.push (accepted e j p) h) f (saveAll a (Tape.raw e p) j g) := by
  induction p using List.reverseRecOn with
  | nil => simpa [saveAll,Tape.fold,Tape.raw,scan,accepted,push_nil] using u
  | append_singleton p x ih =>
    obtain ⟨head,_,dis⟩ := List.nodup_append.mp nd
    have left : ∀ i ∈ p, i ∈ p ++ [x] := fun _ m => List.mem_append_left _ m
    have m : x ∈ p ++ [x] := by simp
    have used := ih head (fun i n => fresh i (left i n))
      (fun i n => info i (left i n)) (fun i n => lev i (left i n))
    have old : ∀ k, x ∉ (v.push (accepted e j p) h).bucket k := by
      intro k hx
      rcases List.mem_append.mp hx with b|b
      · exact fresh x m k b
      · exact dis x (List.mem_filter.mp (List.mem_filter.mp b).1).1 x List.mem_cons_self rfl
    rw [← Tape.push_raw,saveAll,Tape.fold_push,accepted,List.filter_append,push_twice]
    cases z : drops j (e x) with
    | true =>
      simp only [List.filter_cons,z,Bool.not_true,Bool.false_eq_true,ite_false,
        List.filter_nil,push_nil,ite_true]
      exact used
    | false =>
      simp only [List.filter_cons,z,Bool.not_false,ite_true,List.filter_nil,
        Bool.false_eq_true,ite_false,info x m]
      exact used.push inj old (lev x m)

end

/-! A change of paths at a pivot needs no refresh of existing slots.
Installation writes the new strands in the prescribed sorted order. -/
section
variable {t : UMP.HI.State V F} {d : Step2 V} {b : UMP.HI.Fork V}

def Housed (e : V → ℕ) (c : Config V) (s : UMP.HI.State V F) (a : Shelves) :=
  Contains e s.vl (fun i => strand e c (s.path i)) a

theorem Housed.str (u : Housed e c s a) (m : s.Listed x) :
    a.2.2 (e x) = strand e c (s.path x) := by
  obtain ⟨k,n⟩ := m
  exact Contains.info u k x n

variable [Field F] [Fintype V] [DecidableEq F]

theorem Housed.seats (u : Housed e c s a) (ok : c.ChartSource s) (m : s.Listed x) :
    a.2.1 (e x) = seat c s x :=
  Contains.index u _ _ (listed_label ok m).2

theorem Housed.pivot (u : Housed e c s a) (ok : c.ChartSource s) (sp : c.Splice s d) :
    Housed e c (s.pivot d) a :=
  Contains.relate u fun k i hi =>
    (retained e ok.2.2.1.walks sp (ok.1.1.places.slots k i hi).1).symm

omit [Fintype V] [Field F] [DecidableEq F] in
theorem Housed.install (u : Housed e c t a) (inj : Function.Injective e)
    (old : ∀ i, t.Listed i → t.labeled i = true)
    (paths : V → List V) (ret : Option (V × V))
    (dropped : ∀ z ∈ entrances t b.arms, drops j (e z) = t.retired z)
    (w : ∀ z ∈ entrances t b.arms, g (e z) = strand e c (paths z)) :
    Housed e c (t.install c (t.batch c b) paths ret)
      (saveAll a (Tape.raw e (t.batch c b)) j g) := by
  let p := t.batch c b
  let out := t.install c p paths ret
  let f := fun z => strand e c (out.path z)
  have prior : Contains e t.vl f a := by
    refine Contains.relate u ?_
    intro k z hz
    have n := UMP.HI.State.old_batch (c := c) (f := b) (old _ ⟨k,hz⟩)
    exact congrArg (strand e c) (UMP.HI.State.install_old n (paths := paths) (ret := ret)).1.symm
  have fresh : ∀ z ∈ p, ∀ k, z ∉ t.vl.bucket k := fun z hz k m =>
    Bool.noConfusion ((UMP.HI.State.batch_mem.mp hz).2.symm.trans (old _ ⟨k,m⟩))
  have updated (z : V) (hz : z ∈ p) : f z = strand e c (paths z) := by
    exact congrArg (strand e c) (UMP.HI.State.install_new (c := c) (s := t) hz
      (paths := paths) (ret := ret)).1
  have kept : accepted e j p = t.live p := by
    apply List.filter_congr
    intro z hz
    rw [dropped z ((batch_in _ _ _ z).mp hz)]
  have step := prior.many (j := j) (h := fun z => Path.level c.real (paths z)) (g := g) inj
    UMP.HI.State.batch_nodup fresh
    (fun z hz => (w z ((batch_in _ _ _ z).mp hz)).trans (updated z hz).symm)
    (fun z hz => by rw [updated z hz];rfl)
  rw [kept] at step
  exact step

end

end

end NR53.Ordinary.HI
