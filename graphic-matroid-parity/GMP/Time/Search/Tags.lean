import GMP.Time.Search.Present

/-!
# Source, distance, presence and eligibility of an HI label

An entry with a zero source is unlabeled. The known flag distinguishes
a pending entrance from an unseen input label, and a labeled source
from an ordinary labeled position.
-/

namespace GMP.Search.Tags

open GMP.Cost GMP.Graphic UMP.HI Names Ordered.Input Climb Change

abbrev Entry := ℕ × ℕ × Bool × Bool
abbrev Table := Array Entry

namespace Entry

abbrev source (a : Entry) := a.1
abbrev height (a : Entry) := a.2.1
abbrev known (a : Entry) := a.2.2.1
abbrev live (a : Entry) := a.2.2.2

def idle (known : Bool) : Entry := (0,0,known,false)
def root (i : ℕ) : Entry := (i,0,false,true)
def member (i h : ℕ) (live : Bool) : Entry := (i,h,true,live)

end Entry

def get (s : Table) (i : ℕ) := s[i]?.getD (Entry.idle false)

variable {n m k : ℕ} {x y z b : Node n m} {t w : State (Node n m) Bit}
  {A : UMP.PairMatrix Bit n m} {s : UMP.Selection m}
  {d : Change.Plan} {xs : List (Node n m)} {live : Node n m → Bool}
  {p : Table} {c : Config (Node n m)}

def origin (t : State (Node n m) Bit) (z : Node n m) :=
  ((t.path z).head?.map num).getD 0

open scoped Classical in
noncomputable def data (c : Config (Node n m)) (t : State (Node n m) Bit) (z : Node n m) : Entry :=
  if t.labeled z then (origin t z,c.height t z,t.known z,decide (t.Listed z))
  else Entry.idle (t.known z)

theorem origin_pos (old : Config.Forest t) (hz : t.labeled z = true) : 0 < origin t z := by
  obtain ⟨x,l,e⟩ := List.exists_cons_of_ne_nil (old.paths z hz)
  rw [origin,e]
  exact positive x

theorem data_known : (data c t z).known = t.known z := by
  unfold data; split <;> rfl

theorem labeled_iff (old : Config.Forest t) :
    (data c t z).source ≠ 0 ↔ t.labeled z = true := by
  cases e : t.labeled z
  · simp [data,e,Entry.idle,Entry.source]
  simp [data,e,Entry.source,(origin_pos old e).ne']

theorem data_source (hz : t.labeled z = true) :
    (data c t z).source = origin t z := by rw [data,ite_eq_left hz]

theorem data_height (hz : t.labeled z = true) :
    (data c t z).height = c.height t z := by rw [data,ite_eq_left hz]

theorem data_live (ok : valid A s t) :
    (data (config A s) t z).live = true ↔ t.Listed z := by
  cases e : t.labeled z
  · have off : ¬ t.Listed z := fun mem => Bool.noConfusion (e.symm.trans (listed_label ok mem))
    simp [data,e,Entry.idle,Entry.live,off]
  simp [data,e,Entry.live]

open scoped Classical in
theorem data_initial (c : Config (Node n m)) (M : Node n m → Node n m → Bit) (z : Node n m) :
    data c (c.start M) z = if z ∈ c.roots then Entry.root (num z) else Entry.idle false := by
  by_cases hz : z ∈ c.roots
  · have l : (c.start M).Listed z := ⟨0,hz⟩
    have h : c.height (c.start M) z = 0 := by
      simp [Config.height,Config.start,hz,Path.level,Path.mass]
      exact List.length_filter_le _ _
    have on : (c.start M).labeled z = true := by simp [Config.start,hz]
    simp only [data,ite_eq_left on,h,l,decide_true,ite_eq_left hz]
    simp [origin,Config.start,hz,Entry.root]
  simp [data,Config.start,hz]

structure Stores (p : Table) (c : Config (Node n m)) (t : State (Node n m) Bit) : Prop where
  size : p.size = Tree.capacity n m
  reads : ∀ z, get p (num z) = data c t z

theorem Stores.same (h : Stores p c t) (hx : t.labeled x = true) (hy : t.labeled y = true)
    (old : Config.Forest t) :
    (get p (num x)).source = (get p (num y)).source ↔ c.model.sameRoot t x y = true := by
  obtain ⟨u,a,e⟩ := List.exists_cons_of_ne_nil (old.paths x hx)
  obtain ⟨v,b,f⟩ := List.exists_cons_of_ne_nil (old.paths y hy)
  rw [h.reads,h.reads,data_source hx,data_source hy]
  simp [origin,Config.model,Config.interface,e,f,Names.injective.eq_iff]

theorem Stores.unseen (h : Stores p c t) (old : Config.Forest t) :
    (get p (num z)).known = false ∧ (get p (num z)).source = 0 ↔ c.model.unseen t z = true := by
  rw [h.reads,data_known]
  have l := (labeled_iff (c := c) (z := z) old).not
  simp only [ne_eq,not_not,Bool.not_eq_true] at l
  simp [Config.model,Config.interface,l]

end GMP.Search.Tags
