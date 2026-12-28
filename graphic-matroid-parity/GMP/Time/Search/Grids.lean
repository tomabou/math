import GMP.Time.Search.Slots

/-!
# Exact refinement of the two HI scans

The scan invariants of the pinned HI development imply that the
first currently live event is sufficient. Fresh same-day positions
in Join and immediate insertions in Grow are covered by these
invariants, without rebuilding a list of slots.
-/

namespace GMP.Search.Ordered

open UMP.HI Position

abbrev GrowKey := ℕ ×ₗ ℕ
abbrev JoinKey := ℕ ×ₗ GrowKey

def growKey (i j : ℕ) : GrowKey := toLex (i,j)
def joinKey (h i j : ℕ) : JoinKey := toLex (h,growKey i j)

variable {S V Q : Type} (m : Model S V) (P : S → Prop) (k : ℕ)

def grow : Grid GrowKey S V where
  keys := rect m.width m.inputs
  live s z := m.Free s k (ofLex z).1 (ofLex z).2
  act z := m.growOne k (ofLex z).1 (ofLex z).2
  inv := m.Ready P k

def join : Grid JoinKey S V where
  keys := batch (k+1) (k+1) (rect m.width m.width)
  live s z := k < (ofLex z).1 ∧ (ofLex z).1 ≤ 2*k+1 ∧
    m.Edge s (ofLex z).1 (ofLex (ofLex z).2).1
      (2*k+1-(ofLex z).1) (ofLex (ofLex z).2).2
  act z := m.inspectOne k (ofLex z).1 (ofLex (ofLex z).2).1 (ofLex (ofLex z).2).2
  inv := m.Grown P k

theorem grow_scan (s : S) :
    scan (grow m P k).act (grow m P k).keys s = m.lower k s :=
  scan_rect _ _ _ _

theorem join_scan (s : S) :
    scan (join m P k).act (join m P k).keys s = m.upper k s := by
  rw [join]
  dsimp only
  rw [scan_batch,Model.upper]
  congr 2
  funext a t
  exact scan_rect _ _ _ _

variable {m P k} {s : S} {h i j : ℕ}

theorem growing (r : m.Ready P k s) (f : (grow m P k).First s (growKey i j)) :
    m.Growing P k i j s := by
  refine ⟨r.good,r.fits,r.edge,?_⟩
  intro p a b e
  rcases (r.free p a b e).eq_or_lt with eq | lt
  · subst p
    exact .inr ⟨rfl,Prod.Lex.toLex_le_toLex.mp (f.2 (growKey a b) e)⟩
  exact .inl lt

theorem inspecting (r : m.Grown P k s) (f : (join m P k).First s (joinKey h i j)) :
    m.Inspecting P k h i j s := by
  refine ⟨r,?_⟩
  intro p a q b e sum
  have order := e.1
  have shift : q = 2*k+1-p := by omega
  subst q
  have cmp := f.2 (joinKey p a b) ⟨show k < p by omega,show p ≤ 2*k+1 by omega,e⟩
  simpa only [joinKey,growKey,Prod.Lex.toLex_le_toLex] using cmp

theorem grow_law (law : m.Law P) (k : ℕ) : (grow m P k).Law := by
  refine ⟨sorted_rect _ _,?_,?_,?_⟩
  · rintro s ⟨i,j⟩ (r : m.Ready P k s) e
    exact mem_rect.mpr (r.fits.free k i j e)
  · intro _ _ _ _ miss
    exact Model.growOne_miss miss
  · rintro s ⟨i,j⟩ t (r : m.Ready P k s) first step
    have bounds := r.fits.free k i j first.1
    have g := law.growOne_spec (growing r first) bounds.1 bounds.2
    change m.growOne k i j s = .done t at step
    rw [step] at g
    change m.Growing P k i (j+1) t at g
    refine ⟨⟨g.good,g.fits,g.edge,?_⟩,?_⟩
    · intro p a b e
      have := g.free _ _ _ e
      omega
    · rintro ⟨a,b⟩ e
      have := g.free k a b e
      change growKey i j < growKey a b
      simp only [growKey,Prod.Lex.toLex_lt_toLex]
      omega

theorem mem_join_key {z : ℕ} :
    joinKey h i j ∈ batch (k+1) (k+1) (rect z z) ↔
      k < h ∧ h ≤ 2*k+1 ∧ i < z ∧ j < z := by
  rw [joinKey,mem_batch]
  change k+1 ≤ h ∧ h < k+1+(k+1) ∧ atSlot i j ∈ rect z z ↔ _
  rw [mem_rect]
  omega

theorem join_law (law : m.Law P) (k : ℕ) : (join m P k).Law := by
  refine ⟨sorted_batch _ _ (sorted_rect _ _),?_,?_,?_⟩
  · rintro s ⟨h,i,j⟩ (r : m.Grown P k s) ⟨lo,hi,e⟩
    obtain ⟨wi,wj,_⟩ := r.fits.edge _ _ _ _ e
    exact mem_join_key.mpr ⟨lo,hi,wi,wj⟩
  · rintro s ⟨h,i,j⟩ _ mem miss
    obtain ⟨lo,hi,_⟩ := mem_join_key.mp mem
    exact Model.inspectOne_miss lo (fun e => miss ⟨lo,hi,e⟩)
  · rintro s ⟨h,i,j⟩ t (r : m.Grown P k s) first step
    obtain ⟨lo,hi,e⟩ := first.1
    obtain ⟨wi,wj,_⟩ := r.fits.edge _ _ _ _ e
    have g := law.inspectOne_spec (inspecting r first) lo hi wi wj
    change m.inspectOne k h i j s = .done t at step
    rw [step] at g
    change m.Inspecting P k h i (j+1) t at g
    refine ⟨g.toGrown,?_⟩
    rintro ⟨p,a,b⟩ ⟨_,hp,e⟩
    change p ≤ 2*k+1 at hp
    have := g.cursor p a (2*k+1-p) b e (by omega)
    change joinKey h i j < joinKey p a b
    simp only [joinKey,growKey,Prod.Lex.toLex_lt_toLex]
    omega

/-- The lower dispatcher has no dependence on the number of inactive
slots, except for the value of its numerical fuel guard. -/
theorem lower_eq {M : Machine GrowKey Q V} {view : Q → S} {valid : Q → Prop}
    (R : Refines (grow m P k) M view valid) (law : m.Law P) {q : Q}
    (good : valid q) (r : m.Ready P k (view q)) :
    observe view (M.run (m.width * m.inputs + 1) q).1 = m.lower k (view q) ∧
      valid (M.run (m.width * m.inputs + 1) q).1.state := by
  rw [← grow_scan m P]
  exact R.correct (grow_law law k) (by simp [grow]) good r

/-- A single upper dispatcher handles all high buckets of a day. -/
theorem upper_eq {M : Machine JoinKey Q V} {view : Q → S} {valid : Q → Prop}
    (R : Refines (join m P k) M view valid) (law : m.Law P) {q : Q}
    (good : valid q) (r : m.Grown P k (view q)) :
    observe view (M.run ((k+1) * (m.width * m.width) + 1) q).1 = m.upper k (view q) ∧
      valid (M.run ((k+1) * (m.width * m.width) + 1) q).1.state := by
  rw [← join_scan m P]
  exact R.correct (join_law law k) (by simp [join]) good r

end GMP.Search.Ordered
