import NR53.TripleWrite
import NR53.TaggedSet

/-! Three destinations per axis suffice. The scan permits repetitions
and extra axes, so its proof needs coverage but no inverse permutation. -/
set_option autoImplicit false
namespace NR53.Ordinary.HI
open UMP.HI UMP.HI.Config
variable {V F : Type} [DecidableEq V] [Field F] {d : Step2 V}
  {s t : UMP.HI.State V F} {e : V → ℕ} {c : Config V}
  {x y z b : V} {A : V → V → F} {G : Grid F}
open Finset

section
variable {h : MapKey} {l : Ids}

def modify (h : MapKey) (p : Pin) (b : ℕ) (G : Grid F) (l : Ids) :=
  printAll p b (replacement h p G) G l

omit [DecidableEq V] in
theorem lines_cover (e : V → ℕ) {vs : List V} (vis : ∀ i ∈ vs, visits l (e i))
    (mem : (x,y) ∈ d.lines b vs) :
    ∃ u, (u = (pin e d).2.1.2 ∨ visits l u) ∧ covered (pin e d) (e b) u (e x) (e y) := by
  obtain ⟨z,hz,t⟩ := List.mem_flatMap.mp mem
  refine ⟨e z,?_,?_⟩
  · rcases List.mem_cons.mp hz with rfl|m
    · exact .inl rfl
    · exact .inr (vis _ m)
  · cases eq : d.tipRow <;> simp [eq] at t <;> rcases t with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      simp [covered,crossAt,pin,eq]

variable [Fintype V]

theorem modify_ok (inj : Function.Injective e) (old : gridOK e A G)
    (tag : ∀ z, tagged h (pin e d) (e z) = d.inside z)
    (valid : d.Valid c.base A) (two : d.Two A d.g b)
    (axis : ∀ z, d.Outside A z → visits l (e z)) :
    gridOK e (d.after A) (modify h (pin e d) (e b) G l) := by
  classical
  let vs := (univ.filter (fun z => d.Outside A z)).toList
  have onList : ∀ x, x ∈ vs ↔ d.Outside A x := fun x => by simp [vs]
  intro x y
  rw [← replacement_eq inj old tag x y]
  apply print_right
  by_cases same : d.after A x y = A x y
  · left;rw [replacement_eq inj old tag x y,same,old x y]
  · exact .inr (lines_cover e (vs := vs) (fun i m => axis i ((onList _).mp m))
      (two.lines valid (fun _ t => (onList _).mpr t) same))

end

/-! Only the short pool needs a separate list. Each fresh basic bud
is appended, and no lookup or deletion by value is needed. -/
section
variable [Fintype V] {r n m : ℕ} {l : Ids} {big : Bool}

structure ShortLane (r : ℕ) (e : V → ℕ) (c : Config V) (s : UMP.HI.State V F)
    (l : Ids) : Prop where
  size : l.1 ≤ r + (occupied c s).card
  hits : ∀ x ∈ s.pool, c.base x = true → visits l (e x)

def allNames (n : ℕ) : Ids := (n,tab 0 n id)
def lane (n : ℕ) (p : Pin) (l : Ids) := if p.2.2 then l else allNames n
def extendLane (p : Pin) (l : Ids) := if p.2.2 then l else Tape.push l p.2.1.1

theorem visits_push {x i : ℕ} : visits (Tape.push l i) x ↔ visits l x ∨ x = i := by
  simp only [visits,Tape.push]
  constructor
  · rintro ⟨j,h,v⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with a|rfl
    · rw [store_other _ _ a.ne] at v
      exact .inl ⟨j,a,v⟩
    · rw [store_same] at v
      exact .inr v.symm
  · rintro (⟨j,h,v⟩|rfl)
    · exact ⟨j,h.trans (Nat.lt_succ_self _),by rw [store_other _ _ h.ne,v]⟩
    · exact ⟨_,Nat.lt_succ_self _,store_same _ _ _⟩

omit [Field F] [DecidableEq V] in
theorem Pays.space (q : Pays c s t m big) :
    (occupied c s).card + (if big then 1 else 0) ≤ (occupied c t).card := by
  have sub : occupied c s ⊆ occupied c t := by
    intro x h
    obtain ⟨g,v⟩ := (mem_occupied _ _ _).mp h
    exact (mem_occupied _ _ _).mpr ⟨g,q.keep x v⟩
  split
  next b =>
    obtain ⟨z,h,i,j⟩ := q.extra b
    exact card_lt_card ⟨sub,fun rev =>
      i ((mem_occupied _ _ _).mp (rev ((mem_occupied _ _ _).mpr ⟨h,j⟩))).2⟩
  · exact card_le_card sub

omit [Field F] [DecidableEq V] in
theorem ShortLane.keep (u : ShortLane r e c s l) (q : Pays c s t m big)
    (same : t.pool = s.pool) : ShortLane r e c t l :=
  ⟨u.size.trans (Nat.add_le_add_left ((Nat.le_add_right _ _).trans q.space) _),by
    rw [same];exact u.hits⟩

theorem ShortLane.more (u : ShortLane r e c s l) (q : Pays c s t m (!d.tipRow))
    (pool : t.pool = d.swap s.pool) (v : d.Valid c.base s.A) :
    ShortLane r e c t (extendLane (pin e d) l) := by
  constructor
  · have size := u.size
    have extra := q.space
    cases b : d.tipRow <;> simp [extendLane,pin,b,Tape.push] at extra ⊢ <;> omega
  · intro x hx bx
    rw [pool,Step2.swap] at hx
    rcases mem_insert.mp hx with eq|old
    · subst x
      have h : d.tipRow = false := by simpa [v.sideB] using bx
      simp [extendLane,pin,h,visits_push]
    · have m := u.hits x (mem_erase.mp old).2 bx
      unfold extendLane
      split
      · exact m
      · exact visits_push.mpr (.inl m)

omit [DecidableEq V] in
theorem ShortLane.axis (u : ShortLane r e c s l) (lim : ∀ i, e i < n)
    (v : d.Valid c.base s.A) (pool : ∀ z, d.Outside s.A z → z ∈ s.pool) {z : V}
    (h : d.Outside s.A z) : visits (lane n (pin e d) l) (e z) := by
  have band : d.Band s.A d.g d.g z d.bud := ⟨.inr h,.inl rfl⟩
  have side := band.side v
  unfold lane
  split
  next b => exact u.hits _ (pool _ h) (side.trans b)
  · exact ⟨e z,lim z,by simp [allNames,tab,lim z]⟩

end

end NR53.Ordinary.HI
