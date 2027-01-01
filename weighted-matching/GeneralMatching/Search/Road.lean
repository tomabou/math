import GeneralMatching.Search.Enter

/-! 外側から二段ずつ上る道と、その単純性。 -/
namespace GM.Search
open Finset
noncomputable section

abbrev Slab := ℕ × ℕ × ℕ × ℕ × ℕ
abbrev Road := List Slab

def points (p : Road) := p.map Prod.fst
def mids (p : Road) := p.map fun x => x.2.1
def feet (p : Road) := (points p).toFinset
def sites (p : Road) := (mids p).toFinset
def zone (p : Road) := feet p ∪ sites p

inductive Trail (B : Board) (s : Paint) : ℕ → Road → ℕ → Prop
  | stop {i} : i ∈ light B s → Trail B s i [] i
  | step {i j f e k p a} : Hop B s i j f e k → Trail B s k p a →
      Trail B s i ((i,j,f,e,k)::p) a

variable {B B' : Board} {s t : Paint} {i j k a b e f g u v x z d n : ℕ} {S T : Nodes}

variable {p q r : Road}

@[simp] theorem mem_feet : i ∈ feet p ↔ i ∈ points p := List.mem_toFinset
@[simp] theorem mem_sites : i ∈ sites p ↔ i ∈ mids p := List.mem_toFinset
@[simp] theorem points_cons (a : Slab) (p : Road) : points (a::p) = a.1 :: points p := rfl
@[simp] theorem mids_cons (a : Slab) (p : Road) : mids (a::p) = a.2.1 :: mids p := rfl
@[simp] theorem feet_cons (a : Slab) (p : Road) : feet (a::p) = insert a.1 (feet p) := by
  rw [feet,points_cons,List.toFinset_cons]; rfl
@[simp] theorem sites_cons (a : Slab) (p : Road) : sites (a::p) = insert a.2.1 (sites p) := by
  rw [sites,mids_cons,List.toFinset_cons]; rfl
@[simp] theorem feet_append (p q : Road) : feet (p++q) = feet p ∪ feet q := by
  simp [feet,points]
@[simp] theorem sites_append (p q : Road) : sites (p++q) = sites p ∪ sites q := by
  simp [sites,mids]
@[simp] theorem feet_nil : feet [] = ∅ := rfl
@[simp] theorem sites_nil : sites [] = ∅ := rfl

namespace Trail
theorem beginAt (h : Trail B s i p a) : i ∈ light B s := by
  cases h with
  | stop t => exact t
  | step a => exact a.child_mem

theorem endAt (h : Trail B s i p a) : a ∈ light B s := by
  induction h with
  | stop t => exact t
  | step _ _ ih => exact ih

theorem append (h : Trail B s i p a) (w : Trail B s a q b) : Trail B s i (p++q) b := by
  induction h with
  | stop => exact w
  | step a _ ih => exact .step a (ih w)

theorem first (h : Trail B s i p a) : i ∈ feet p ∨ i = a := by
  cases h with
  | stop => exact .inr rfl
  | step => exact .inl (mem_feet.mpr List.mem_cons_self)

theorem position (h : Trail B s i p a) (hi : x ∈ feet p) :
    ∃ q r, p = q ++ r ∧ Trail B s i q x ∧ Trail B s x r a ∧ 0 < r.length := by
  induction h with
  | stop => simp at hi
  | @step i j f e k p a t h ih =>
    rw [feet_cons] at hi
    rcases mem_insert.mp hi with rfl|hx
    · exact ⟨[],_,rfl,.stop t.child_mem,.step t h,Nat.succ_pos _⟩
    obtain ⟨q,r,rfl,x,y,c⟩ := ih hx
    exact ⟨_::q,r,rfl,.step t x,y,c⟩

theorem atFoot (h : Trail B s i p a) (hi : x ∈ feet p) :
    ∃ j f e k, Hop B s x j f e k ∧ j ∈ sites p ∧ (k ∈ feet p ∨ k = a) := by
  obtain ⟨q,r,rfl,_,u,c⟩ := h.position hi
  cases u with
  | stop => contradiction
  | step t w =>
    refine ⟨_,_,_,_,t,by simp only [sites_append,sites_cons]; exact mem_union_right _ (mem_insert_self ..),?_⟩
    rw [feet_append,feet_cons]
    exact w.first.imp_left fun a => mem_union_right _ (mem_insert_of_mem a)

theorem atSite (h : Trail B s i p a) (hj : j ∈ sites p) :
    ∃ x f e k, Hop B s x j f e k ∧ x ∈ feet p ∧ (k ∈ feet p ∨ k = a) := by
  induction h with
  | stop => simp at hj
  | step t w ih =>
    rw [sites_cons] at hj
    rw [feet_cons]
    rcases mem_insert.mp hj with rfl|hj
    · exact ⟨_,_,_,_,t,mem_insert_self ..,w.first.imp_left (fun a => mem_insert_of_mem a)⟩
    obtain ⟨_,_,_,_,b,d,e⟩ := ih hj
    exact ⟨_,_,_,_,b,mem_insert_of_mem d,e.imp_left (fun a => mem_insert_of_mem a)⟩

theorem cover (h : Trail B s i p a) : feet p ⊆ light B s \ free B s := by
  intro x hx
  obtain ⟨_,_,_,_,t,_⟩ := h.atFoot hx
  exact t.linked

theorem under (h : Trail B s i p a) : sites p ⊆ dark B s := by
  intro x hx
  obtain ⟨_,_,_,_,t,_⟩ := h.atSite hx
  exact t.mid_mem

theorem finish_unique (h : Trail B s i p a) (t : Trail B s i q b) (ha : s a = start) (hb : s b = start) :
    p = q ∧ a = b := by
  induction h generalizing q with
  | stop =>
    cases t with
    | stop => exact ⟨rfl,rfl⟩
    | step w => simp [w.child,start,out] at ha
  | step w h ih =>
    cases t with
    | stop => simp [w.child,start,out] at hb
    | step z t =>
      obtain ⟨rfl,rfl,rfl,rfl⟩ := w.unique z
      obtain ⟨rfl,rfl⟩ := ih t ha
      exact ⟨rfl,rfl⟩
end Trail

theorem Forest.full (h : Forest B s) (hi : i ∈ light B s) :
    ∃ q b, Trail B s i q b ∧ s b = start := by
  refine h.ground (fun i => ∃ q b, Trail B s i q b ∧ s b = start) ?_ ?_
    _ (mem_light.mp hi).1 (mem_light.mp hi).2
  · intro i hm he
    exact ⟨[],_,.stop (mem_light.mpr ⟨hm,outer_iff.mpr (.inl he)⟩),he⟩
  · rintro i j f e k a ⟨_,_,t,w⟩
    exact ⟨_,_,.step a t,w⟩

theorem Trail.empty_of_cycle (h : Trail B s i p i) (l : Forest B s) : p = [] := by
  obtain ⟨q,b,t,r⟩ := l.full h.beginAt
  have eq := congrArg List.length (((h.append t).finish_unique t r r).1)
  rw [List.length_append] at eq
  exact List.length_eq_zero_iff.mp (by omega)

end
end GM.Search

