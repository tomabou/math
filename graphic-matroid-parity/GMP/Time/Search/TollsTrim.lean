import GMP.Time.Search.MotionActive

/-!
# Budgeting only distinct classes of currently live keys
-/

namespace GMP.Search.Tolls

open GMP.Cost GMP.Graphic UMP.HI Names Ordered Ordered.Input Schedule Judges Motions

variable {K U : Type} {i j k n m N r c : ℕ} {v : Array K} {a : Array U}
  {L M : List K} {p q : K → Prop} {f g : K → ℕ} {x : K}

noncomputable def classes (p : K → Prop) (f : K → ℕ) (L : List K) : Finset ℕ := by
  classical
  exact ((L.filter (fun x => decide (p x))).map f).toFinset

theorem mem : i ∈ classes p f L ↔ ∃ x ∈ L, p x ∧ f x = i := by
  classical
  simp only [classes,List.mem_toFinset,List.mem_map,List.mem_filter,decide_eq_true_eq,and_assoc]

theorem cap (p : K → Prop) (L : List K) (bound : ∀ x, f x < N) :
    (classes p f L).card ≤ N := by
  have h : classes p f L ⊆ Finset.range N := by
    intro i m
    obtain ⟨x,_,_,rfl⟩ := mem.mp m
    exact Finset.mem_range.mpr (bound x)
  simpa using Finset.card_le_card h

theorem all_live (h : ∀ ⦃x⦄, x ∈ v → p x) :
    classes p f v.toList = (v.toList.map f).toFinset := by
  ext i
  rw [mem,List.mem_toFinset,List.mem_map]
  exact exists_congr fun _ => and_congr_right fun h₁ => and_iff_right (h (by simpa using h₁))

theorem unchanged (h : ∀ ⦃x⦄, p x → (x ∈ L ↔ x ∈ M)) (f : K → ℕ) :
    classes p f L = classes p f M := by
  ext i
  rw [mem,mem]
  constructor
  · rintro ⟨x,v,b,e⟩; exact ⟨x,(h b).mp v,b,e⟩
  rintro ⟨x,v,b,e⟩; exact ⟨x,(h b).mpr v,b,e⟩

theorem loss (r : Reduction p f q g n) (L : List K) :
    (classes p f L).card ≤ (classes q g L).card + 2*n := by
  obtain ⟨S,bound,e⟩ := r
  have h : classes p f L ⊆ classes q g L ∪ S := by
    intro i h
    by_cases hit : i ∈ S
    · exact Finset.mem_union_right _ hit
    obtain ⟨x,v,b,rfl⟩ := mem.mp h
    obtain ⟨on,eq⟩ := e b hit
    exact Finset.mem_union_left _ (mem.mpr ⟨_,v,on,eq⟩)
  exact (Finset.card_le_card h).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left bound _))

end GMP.Search.Tolls

/-!
# Funding the sorted suffix and all later guard reads
-/

namespace GMP.Search.Tolls

open GMP.Cost GMP.Graphic UMP.HI Names Ordered Ordered.Input Schedule Judges Motions

variable {K U : Type} {i j k n m N r c : ℕ} {v : Array K} {a : Array U}
  {L M : List K} {p q : K → Prop} {f g : K → ℕ} {x : K}

def rate (N : ℕ) := Screen.rate N + 300

noncomputable def credit (N : ℕ) (p : K → Prop) (f : K → ℕ) (L : List K) :=
  (N - (classes p f L).card)*rate N + L.length*300

theorem empty (N : ℕ) (p : K → Prop) (f : K → ℕ) : credit N p f [] = N*rate N := by
  classical
  simp [credit,classes]

theorem reduce (N : ℕ) (r : Reduction p f q g n) (L : List K) :
    credit N q g L ≤ credit N p f L + n*(2*rate N) := by
  have b : N - (classes q g L).card ≤ N - (classes p f L).card + 2*n := by
    have := loss r L
    omega
  have h := Nat.mul_le_mul_right (rate N) b
  rw [Nat.add_mul,Nat.mul_comm 2 n,Nat.mul_assoc] at h
  unfold credit
  omega

theorem skipped (s : ∀ ⦃x⦄, p x → (x ∈ L ↔ x ∈ M)) (f : K → ℕ)
    (drop : L.length = M.length + n) (N : ℕ) :
    credit N p f M + n*300 = credit N p f L := by
  rw [credit,credit,unchanged s,drop,Nat.add_mul,Nat.add_assoc]

theorem screen [LinearOrder K] {key : ℕ → K} {input : U → ℕ}
    (bound : ∀ x, f x < N) (h : Batch p f key input a v)
    (cst : c ≤ 60+490*a.size+v.size*Screen.rate N) :
    c + credit N p f v.toList ≤ 60+490*a.size+N*rate N := by
  have exactSize := (congrArg Finset.card (all_live (f:=f) h.active)).trans h.count
  have b := cap p v.toList bound
  rw [exactSize] at b
  have e := Nat.sub_add_cancel b
  have tt : (N-v.size)*rate N+v.size*rate N = N*rate N := by rw [← Nat.add_mul,e]
  rw [show v.size*rate N = v.size*Screen.rate N+v.size*300 from Nat.mul_add ..] at tt
  rw [credit,exactSize,Array.length_toList]
  omega

end GMP.Search.Tolls

/-!
# Skipping false scalar keys without losing a live class
-/

namespace GMP.Search.Tolls

open GMP.Cost GMP.Graphic UMP.HI Names Ordered Ordered.Input Schedule Judges Motions

variable {K U : Type} {i j k n m N r c : ℕ} {v : Array K} {a : Array U}
  {L M : List K} {p q : K → Prop} {f g : K → ℕ} {x : K}

abbrev Shelf (K : Type) := Array K × ℕ

def suffix (z : Shelf K) := z.1.toList.drop z.2

theorem lifted : x ∈ suffix (v,i) ↔ ∃ j, i ≤ j ∧ v[j]? = some x := by
  simp only [suffix,List.mem_iff_getElem?,List.getElem?_drop,Array.getElem?_toList]
  constructor
  · rintro ⟨j,h⟩; exact ⟨_,Nat.le_add_right _ _,h⟩
  rintro ⟨j,h,e⟩
  exact ⟨j-i,by rwa [Nat.add_sub_of_le h]⟩

theorem right (v : Array K) (i : ℕ) (h : i ≤ v.size) :
    suffix (v,i) = [] ↔ i = v.size := by
  simp [suffix,List.drop_eq_nil_iff]; omega

theorem first_mem (d : v[i]? = some x) : x ∈ suffix (v,i) := lifted.mpr ⟨_,le_rfl,d⟩

variable [LinearOrder K] {D : Channel K} {z : Shelf K} {t : Body n m} {H : Layout K n m}

structure Open (p : K → Prop) (z : Shelf K) : Prop where
  bound : z.2 ≤ z.1.size
  order : OrderedFrom z.1 z.2
  head : ∀ ⦃x⦄, z.1[z.2]? = some x → p x

theorem Open.exposed {X : Type} (a : Open (H.live t) z) (s : Station X) :
    Exposed H t ((s,z.1),z.2) := ⟨a.bound,a.order,a.head⟩

theorem Open.nonempty (e : Open p z) (h : suffix z ≠ []) :
    ∃ x ∈ suffix z, p x := by
  rcases z with ⟨v,i⟩
  have l := e.bound
  have b : i < v.size := lt_of_le_of_ne l (mt ((right v i l).mpr) h)
  have d := Array.getElem?_eq_getElem b
  exact ⟨_,first_mem d,e.head d⟩

theorem Open.empty (p : K → Prop) : Open p (#[],0) := by
  exact ⟨le_rfl,fun _ _ _ _ _ _ h => by simp at h,fun _ h => by simp at h⟩

theorem Open.batch {key : ℕ → K} {input : U → ℕ}
    (u : Batch p f key input a v) : Open p (v,0) :=
  ⟨Nat.zero_le _,u.sorted _,fun _ h => u.active (Array.mem_of_getElem? h)⟩

end GMP.Search.Tolls

/-!
# Normalizing a suffix after a physical mutation
-/

namespace GMP.Search.Tolls

open GMP.Cost GMP.Graphic UMP.HI Names Ordered Ordered.Input Schedule Judges Motions

variable {K U : Type} {i j k n m N r c : ℕ} {v : Array K} {a : Array U}
  {L M : List K} {p q : K → Prop} {f g : K → ℕ} {x : K}

def trim (D : Channel K) (z : Schedule.Clock × Shelf K) : Run (Schedule.Clock × Shelf K) :=
  Cost.bind (Seek.run D.test D.blank ((z.1,z.2.1),z.2.2)) fun w =>
  ret (w.1.1,w.1.2,w.2)

theorem trim_checked (D : Channel K) : Checked Bit (trim D) := by
  certify_cost [Seek.checked _ _ D.scalar D.tested]

variable [LinearOrder K] {D : Channel K} {z y : Shelf K}

structure Trimmed (p : K → Prop) (f : K → ℕ) (N : ℕ) (z y : Shelf K) (c : ℕ) : Prop where
  head : Open p y
  same : ∀ ⦃x⦄, p x → (x ∈ suffix z ↔ x ∈ suffix y)
  charge : c + credit N p f (suffix y) ≤ 250 + credit N p f (suffix z)

theorem trim_spec (D : Channel K) (u : Schedule.Clock) (p : K → Prop) (f : K → ℕ) (N : ℕ)
    (bound : z.2 ≤ z.1.size) (order : OrderedFrom z.1 z.2)
    (agree : ∀ x, (D.test (u,x)).1 = true ↔ p x) :
    ∃ y c, trim D (u,z) = ((u,y),c) ∧ Trimmed p f N z y c := by
  rcases z with ⟨v,i⟩
  let r := Seek.run D.test D.blank ((u,v),i)
  obtain ⟨same,found,price⟩ := Seek.spec D.test D.blank u v bound
  let j := r.1.2
  change Seek.Found _ _ _ _ i j at found
  have a : i ≤ j := found.start
  have b : j ≤ v.size := found.bound
  have value {h : ℕ} {x : K} (e : v[h]? = some x) :
      (Seek.guard D.test D.blank u v h).1 = true ↔ p x := by
    rw [Seek.guard,e]
    exact agree x
  have valid : Open p (v,j) :=
    ⟨b,fun _ _ _ _ c => order (a.trans c),fun _ e =>
      (value e).mp (found.live (Array.getElem?_eq_some_iff.mp e).choose)⟩
  have keep ⦃x⦄ (h : p x) : x ∈ suffix (v,i) ↔ x ∈ suffix (v,j) := by
    rw [lifted,lifted]
    constructor
    · rintro ⟨l,g,d⟩
      exact ⟨l,le_of_not_gt fun lt => Bool.false_ne_true
        ((found.skipped l g lt).symm.trans ((value d).mpr h)),d⟩
    rintro ⟨l,g,d⟩
    exact ⟨l,a.trans g,d⟩
  refine ⟨(v,j),r.2+1,?_,valid,keep,?_⟩
  · change r.1.1 = (u,v) at same
    change ((r.1.1.1,r.1.1.2,j),r.2+1) = _
    rw [same]
  have drop : (suffix (v,i)).length = (suffix (v,j)).length + (j-i) := by
    simp only [suffix,List.length_drop,Array.length_toList]
    omega
  have paid := skipped keep f drop N
  have t : r.2 ≤ (j-i)*(233+9)+233+10 := price 233 (fun _ _ => D.cost _)
  omega

end GMP.Search.Tolls

