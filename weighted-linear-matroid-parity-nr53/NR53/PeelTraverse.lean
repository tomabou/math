import NR53.PeelPeer
import NR53.PeelBilinear

/-! Each removed record changes two leaf prices and one two-coefficient row. The unused mate slot need not contain a meaningful address. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Reduce.Peel
open Wedge Spin Spin.Fold Replace
variable {F : Type} [Field F] {I : Type*} {n k i o : ℕ}
  {t u : Replace.Packet F} {a b : Slip F (Fin n)} {xs ys : List (Slip F (Fin n))}
open scoped Classical
variable {x y : Item F}
variable [DecidableEq F] {X : Type} {ι : Type*} {T : ι → ℝ}
  {j l p : ℕ} {μ : Fin n → Fin n} {π : Fin n → ℤ} {c h : Fin n}

section

abbrev State (F : Type) := Replace.Packet F × Mem (ℕ × F × F) × Mem ℤ

def updateRow (x : Item F) (j : ℕ) (q : Mem (ℕ × F × F)) :=
  store q j (x.1.1,Fold.changed (q j).2 (q x.1.1).2 (x.2 j))

def updateFee (x : Item F) (j : ℕ) (p : Mem ℤ) :=
  store (store p x.1.1 (p x.1.1 + x.1.2.2.2.1)) j (p j - x.1.2.2.2.1)

def openPair (x : Item F) (j : ℕ) (z : State F) : State F :=
  (z.1,updateRow x j z.2.1,updateFee x j z.2.2)

def Costs (π : Fin n → ℤ) (p : Mem ℤ) := ∀ i : Fin n, p i.val = π i

def Good (μ : Fin n → Fin n) (q : Fin n → F × F) (z : Mem (ℕ × F × F)) :=
  ∀ i : Fin n, (z i.val).2 = q i ∧ ((z i.val).2.2 = 0 ∨ (z i.val).1 = (μ i).val)

variable {mp : Mem (ℕ × F × F)} {q : Fin n → F × F} {p₀ : Mem ℤ}
  {z : State F}
theorem Good.next (u : Good μ q mp) (g : Note n x a) (r : μ (μ a.center) = a.center) :
    Good μ (mix μ a q) (updateRow x (μ a.center).val mp) := by
  intro i
  unfold updateRow
  by_cases t : i = μ a.center
  · subst i
    rw [store_same]
    constructor
    · simp [mix,g.pin,(u _).1,g.row]
    exact .inr (by rw [r];exact g.pin)
  rw [store_other _ _ (mt Fin.ext t),mix,ite_eq_right t]
  exact u i

theorem Costs.next (u : Costs π p₀) (g : Note n x a)
    (e : a.domain = {a.center,c}) (d : a.center ≠ c) :
    Costs (fun i => π i + partFee i a) (updateFee x c.val p₀) := by
  intro i
  simp only [updateFee,g.pin,g.time,store,Fin.val_inj,partFee,e,
    Set.mem_insert_iff,Set.mem_singleton_iff,u i,u a.center,u c]
  by_cases h : i = c
  · subst i;simp [d,sub_eq_add_neg]
  by_cases t : i = a.center
  · subst i;simp [d]
  simp [h,t]

end

/-! Find the second axis and test pair membership by two scalar scans. The scans are needed when the input does not already carry a count and second address. -/
def jump (x : Item F) (i s : ℕ) :=
  if Duo.area x i && !(decide (x.1.1 = i)) then i else s

def pick (x : Item F) := scan x.1.1 (jump x)
def check (n : ℕ) (x : Item F) :=
  masks (Duo.area x) (Duo.both x.1.1 (pick x n)) n

theorem inside (g : Note n x a) (e : i ≤ n) : pick x i < n := by
  induction i with
  | zero => exact g.pin.trans_lt a.center.isLt
  | succ i ih =>
    change jump x i (pick x i) < _
    rw [jump]
    split
    · omega
    exact ih (by omega)

theorem pick_other (g : Note n x a) (u : a.domain = {a.center,c})
    (d : a.center ≠ c) : pick x n = c.val := by
  suffices p : ∀ k ≤ n, c.val < k → pick x k = c.val from p _ le_rfl c.isLt
  intro k y b
  induction k with
  | zero => omega
  | succ k ih =>
    change jump x k (pick x k) = _
    let i : Fin n := ⟨k,y⟩
    have q : Duo.area x k = true ↔ i = a.center ∨ i = c := by
      rw [Duo.area,g.area i,u];rfl
    simp only [jump,Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,g.pin]
    split
    next e =>
      exact congrArg Fin.val ((q.mp e.1).resolve_left
        (fun l => e.2 (congrArg Fin.val l.symm)))
    next e =>
      have f : k ≠ c.val := by
        intro l
        exact e ⟨q.mpr (.inr (Fin.ext l)),fun r => d (Fin.ext (r.trans l))⟩
      exact ih (by omega) (by omega)

theorem check_at (g : Note n x a) (d : pick x n = c.val) :
    check n x = true ↔ a.domain = {a.center,c} := by
  rw [check,masks_ok,d,Set.ext_iff,g.pin]
  apply forall_congr'
  intro i
  rw [← g.area]
  by_cases l : i = a.center
  · simp [Duo.both,Duo.area,store,l]
  by_cases r : i = c
  · simp [Duo.both,Duo.area,store,r]
  simp [Duo.both,Duo.area,store,Fin.val_inj,l,r]

theorem detects (g : Note n x a) (p : Partners μ (twos (a::xs))) :
    check n x = true ↔ tiny a = true := by
  constructor
  · intro u
    let i : Fin n := ⟨pick x n,inside g le_rfl⟩
    exact decide_eq_true ⟨_,_,(check_at g (c:=i) rfl).mp u⟩
  intro t
  obtain ⟨e,d,_⟩ := p a (List.mem_filter.mpr ⟨List.mem_cons_self ..,t⟩)
  exact (check_at g (pick_other g e d)).mpr e

/-! Postorder collection of the two-axis basis changes, prices, and surviving records. The pass can also consume previously computed flags. -/
section
variable {mp : Mem (ℕ × F × F)} {q : Fin n → F × F} {p₀ : Mem ℤ}
  {z : State F}

abbrev Tags := Mem (Bool × ℕ)
def advise (n : ℕ) (x : Item F) := (check n x,pick x n)
def marks (n : ℕ) (t : Replace.Packet F) := tab (false,0) t.1 (fun k => advise n (fetch t k))

def action (n : ℕ) (x : Item F) (v : Bool × ℕ) (z : State F) : State F :=
  if v.1 then openPair x v.2 z else (put n z.1 z.1.1 x,z.2)

def walk (n : ℕ) (t : Replace.Packet F) (p : Mem ℤ) (tags : Tags) :=
  scan ((first n t,(fun _ => (0,1,0)),p) : State F) (fun k => action n (fetch t k) (tags k))

def finish (n : ℕ) (t : Replace.Packet F) (p : Mem ℤ) :=
  walk n t p (marks n t) t.1

def Gathers (μ : Fin n → Fin n) (xs : List (Slip F (Fin n))) (π : Fin n → ℤ) (z : State F) :=
  Stack n z.1 (broad xs) ∧ Good μ (totalMix μ (twos xs)) z.2.1 ∧ Costs (posted xs π) z.2.2

theorem action_keeps (r : Gathers μ xs π z) (g : Note n x a) (v : Partners μ (twos (a::xs))) :
    Gathers μ (a::xs) π (action n x (advise n x) z) := by
  by_cases b : tiny a = true
  · obtain ⟨e,d,l⟩ := v a (List.mem_filter.mpr ⟨List.mem_cons_self ..,b⟩)
    have t : twos (a::xs) = a::twos xs := by simp [twos,b]
    have f : posted (a::xs) π = (fun i => posted xs π i + partFee i a) := by
      ext i;simp [posted,t,changeBy];ring
    have y : broad (a::xs) = broad xs := by simp [broad,b]
    simp only [Gathers,action,advise,(detects g v).mpr b,pick_other g e d,↓reduceIte,
      y,f,t,openPair]
    exact ⟨r.1,Good.next r.2.1 g l,Costs.next r.2.2 g e d⟩
  have t : twos (a::xs) = twos xs := by simp [twos,b]
  have f : posted (a::xs) π = posted xs π := by ext i;simp [posted,t]
  have y : broad (a::xs) = a::broad xs := by simp [broad,b]
  simp only [Gathers,action,advise,mt (detects g v).mp b,y,f,t]
  refine ⟨?_,r.2⟩
  rw [r.1.1]
  exact place r.1.2 g

theorem travel {tags : Tags} (m : Read (orderTag n t) 0 xs) (v : Partners μ (twos xs))
    (a : Costs π p₀) (d : ∀ k < t.1, tags k = advise n (fetch t k)) :
    Gathers μ xs π (walk n t p₀ tags xs.length) := by
  induction xs with
  | nil =>
    rw [Gathers,empty_post]
    exact ⟨⟨rfl,trivial⟩,fun i => ⟨rfl,.inl rfl⟩,a⟩
  | cons b xs ih =>
    rw [Read,Nat.zero_add,has_note] at m
    have q : Partners μ (twos xs) := by
      intro u l
      obtain ⟨s,y⟩ := List.mem_filter.mp l
      exact v _ (List.mem_filter.mpr ⟨List.mem_cons_of_mem b s,y⟩)
    change Gathers μ _ _ (action n (fetch t xs.length) (tags xs.length) (walk n t p₀ tags xs.length))
    rw [d _ m.1.1]
    exact action_keeps (ih m.2 q) m.1.2 v

theorem gather (m : Stack n t xs) (v : Partners μ (twos xs)) (a : Costs π p₀) :
    Gathers μ xs π (finish n t p₀) := by
  rw [finish,m.1]
  exact travel m.2 v a (fun k h => by simp [marks,tab,h])

/-! Materialize only the true-side rows. An unused address does not affect a read because its coefficient vanishes. -/
section
open Matrix Skew
variable {C D : Matrix (Fin n) (Fin n) F} {side : Fin n → Bool} {y₀ : Flip.Board F}

def sample (mp : Mem (ℕ × F × F)) (x : Flip.Board F) (i j : ℕ) :=
  termTwo (mp i).2 (mp j).2 (Flip.cell x i j) (Flip.cell x i (mp j).1)
    (Flip.cell x (mp i).1 j) (Flip.cell x (mp i).1 (mp j).1)

def crop (x : Flip.Board F) (mp : Mem (ℕ × F × F)) (rows : Ids) :=
  rectangle rows.1 x.1 (fun k j => sample mp x (rows.2 k) j)

def output (x : Flip.Board F) (mp : Mem (ℕ × F × F)) : Flip.Board F :=
  let rows := enumerate x.2.1 x.1
  (x.1,x.2.1,Flip.writeRows rows.2 (crop x mp rows) rows.1)

theorem Good.sample_eq (u : Good μ q mp) (v : Flip.Encodes y₀ C side) (i j : Fin n) :
    sample mp y₀ i.val j.val = pairsAt μ C q i j := by
  simp only [sample,pairsAt,Matrix.of_apply,← (u i).1,← (u j).1,termTwo]
  rcases (u i).2 with a|a <;> rcases (u j).2 with b|b <;>
    simp [a,b,v.read]

theorem Good.result (u : Good μ q mp) (v : Flip.Encodes y₀ C side)
    (e : pairsAt μ C q = D) (d : Alt D) (r : ∀ i, side (μ i) = side i) :
    Flip.Encodes (output y₀ mp) D side := by
  subst D
  refine ⟨v.size,v.color,?_,d,pairs_grade v.graded r⟩
  intro i j h
  have f := enumerate_spec y₀.2.1 y₀.1
  have b : i.val < y₀.1 := v.size.symm ▸ i.isLt
  have c : j.val < y₀.1 := v.size.symm ▸ j.isLt
  obtain ⟨k,t,s⟩ := f.all i.val b ((v.color i).trans h)
  rw [← u.sample_eq v]
  simp only [output,crop,← s,Flip.writes _ f.inject k t,rectangle_in _ t c]

end

/-! The surviving packet has no support of size one or two, and does not increase the number of records. -/
def zone (n : ℕ) (t : Replace.Packet F) (k : ℕ) :=
  {i : Fin n | (fetch t k).1.2.2.2.2 i.val = true}

def Wide (n : ℕ) (t : Replace.Packet F) := ∀ k < t.1, ¬ Tiny (zone n t k)

theorem reads_wide (u : Read (orderTag n t) 0 xs) (g : ∀ a ∈ xs, ¬Tiny a.domain) :
    ∀ k < xs.length, ¬Tiny (zone n t k) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [Read,Nat.zero_add,has_note] at u
    intro k l
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl|e
    · have c : zone n t xs.length = a.domain := Set.ext (fun i => u.1.2.area i)
      rw [c]
      exact g _ (List.mem_cons_self ..)
    exact ih u.2 (fun a v => g _ (List.mem_cons_of_mem _ v)) k e

theorem wide (g : Stack n t (broad xs)) : Wide n t := by
  rw [Wide,g.1]
  apply reads_wide g.2
  intro a h z
  have e := (List.mem_filter.mp h).2
  simp [tiny,z] at e

def send (x : Flip.Board F) (z : State F) : Tableau F × Replace.Packet F :=
  ((output x z.2.1,z.2.2),z.1)

def applyTo (n : ℕ) (x : Tableau F) (t : Replace.Packet F) :=
  send x.1 (finish n t x.2)

def clean (n : ℕ) (x : Tableau F) (t : Replace.Packet F) :=
  applyTo n x (pack n t)

theorem size_walk (n : ℕ) (t : Replace.Packet F) (p : Mem ℤ) (tags : Tags) (k : ℕ) :
    (walk n t p tags k).1.1 ≤ k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    change (action n (fetch t k) (tags k) (walk n t p tags k)).1.1 ≤ _
    rw [action]
    split
    · exact ih.trans (Nat.le_succ _)
    exact Nat.succ_le_succ ih

theorem size_clean (n : ℕ) (x : Tableau F) (t : Replace.Packet F) :
    (clean n x t).2.1 ≤ t.1 := (size_walk n (pack n t) x.2 _ _).trans (count n t)

end

end NR53.Branched.Reduce.Peel
