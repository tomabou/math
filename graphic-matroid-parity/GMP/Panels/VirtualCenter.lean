import GMP.Panels.VirtualSeed

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u : ℕ} {y : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}
  {W : Finset (Node n m)}

open Sum GMP.Search.Names GMP.Shell.Meta
open scoped Classical

variable {J K : h.Peak} {p : h.Loose} {g : h.Group} {z : Fin n}

variable {v : h.Tile} {d : h.Draft} {q : Option (Node n m)}
variable {b c : Bool} {r w : Row n m}

def central (r w : Row n m) :=
  ∃ d : h.Draft, h.indexLevel d.group d.step = k+1 ∧
    h.position (.inr d) false = r ∧ h.position (.inr d) true = w

def tests (_h : FrozenChart G s t k a) : Array (ℕ × ℕ) :=
  (GMP.Shell.setup a.positions a.scans m (2*k+1) (k+1)).1.1.2.2

theorem tests_length : h.tests.size ≤ numRecords n m := by
  have e : h.tests.toList = GMP.Shell.queries h.rawSlots (k+1) := h.prepared.rows.tests
  rw [← Array.length_toList,e,GMP.Shell.queries,List.length_map]
  exact (List.length_filter_le _ _).trans (by rw [List.length_range,h.slot_count])

theorem tests_physical (z : ℕ × ℕ) :
    z ∈ h.tests.toList ↔
      ∃ r w : Row n m, h.central r w ∧ (r.val,w.val) = z := by
  have e : h.tests.toList = GMP.Shell.queries h.rawSlots (k+1) := h.prepared.rows.tests
  rw [e,GMP.Shell.queries,List.mem_map]
  constructor
  · rintro ⟨i,m,rfl⟩
    rw [List.mem_filter,List.mem_range,decide_eq_true_eq] at m
    obtain ⟨v,rfl⟩ := h.slot_cover m.1 m.2.1
    have band := m.2.2
    rw [h.at_slot,h.info_level] at band
    rcases v with z|d
    · exact (Nat.zero_ne_add_one _ band).elim
    exact ⟨_,_,⟨d,band,rfl,rfl⟩,rfl⟩
  rintro ⟨r,w,⟨d,band,rfl,rfl⟩,rfl⟩
  refine ⟨h.slotId (.inr d),?_,rfl⟩
  rw [List.mem_filter,List.mem_range,h.slot_count,decide_eq_true_eq,h.at_slot]
  exact ⟨h.raw_bound _,h.meta_active _,(h.info_level _).trans band⟩

theorem central_left (e : h.central r w) :
    second r = false ∧ second w = true ∧ h.rank r = k+1 ∧ h.rank w = k+1 ∧
    ∃ d : h.Draft, h.unpack r = some (.inr d) ∧ h.unpack w = some (.inr d) := by
  obtain ⟨d,band,rfl,rfl⟩ := e
  have left := h.unpack_pos (h.printed_primary (.inr d))
  have right := h.unpack_pos (v := .inr d) (b := true) (fun _ => band)
  exact ⟨h.position_side _ _,h.position_side _ _,(h.rank_of left).trans band,
    (h.rank_of right).trans band,_,left,right⟩

theorem central_of (read : h.unpack w = some (.inr d)) (right : second w = true) :
    h.central (h.position (.inr d) false) w := by
  rw [h.unpack_iff,right] at read
  exact ⟨d,read.1 rfl,rfl,read.2⟩

open Stack

theorem tests_schedule {S X : Type} {D : Backend S} (B : Arena D X (numRows n m))
    (centre : B.central = h.central) :
    ∃ xs, B.Scheduled h.tests 0 xs ∧ xs.length = h.tests.size ∧
      ∀ r w, (r,w) ∈ xs ↔ h.central r w := by
  suffices ∀ (l : List (ℕ × ℕ)) (j : ℕ), l = h.tests.toList.drop j →
      ∃ xs, B.Scheduled h.tests j xs ∧ xs.length = l.length ∧
        ∀ r w, (r,w) ∈ xs ↔ (r.val,w.val) ∈ l by
    obtain ⟨xs,sch,len,m⟩ := this _ 0 rfl
    refine ⟨xs,sch,len.trans Array.length_toList,fun r w => ?_⟩
    rw [m,List.drop_zero,h.tests_physical]
    exact ⟨fun ⟨i,j,e,id⟩ => by
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj id |>.imp Fin.ext Fin.ext
      exact e,fun e => ⟨_,_,e,rfl⟩⟩
  intro l
  induction l with
  | nil => exact fun _ _ => ⟨[],.nil _,rfl,by simp⟩
  | cons z l ih =>
    intro j eq
    have idx : h.tests[j]? = some z := by
      have id := congrArg List.head? eq
      simpa using id.symm
    have mem : z ∈ h.tests.toList := Array.mem_toList_iff.mpr (Array.mem_of_getElem? idx)
    obtain ⟨r,w,e,rfl⟩ := (h.tests_physical z).mp mem
    obtain ⟨xs,sch,len,m⟩ := ih (j+1) (by simpa using congrArg List.tail eq)
    refine ⟨(r,w)::xs,.cons (centre.symm ▸ e) idx sch,by simp [len],?_⟩
    intro i j
    simp [m,Fin.ext_iff]

end GMP.Panels.FrozenChart
