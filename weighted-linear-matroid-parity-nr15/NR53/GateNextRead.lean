import NR53.GateRankCut

/-! A barrier at an old file cut is specified by the first subsequent matching axis, with the tail handle as a genuine sentinel. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.OrderTree.Log
open Finset
variable {H n j a u k r c b : ℕ} {S U : Finset ℕ}
  {A B E K : Finset (Fin n)} {x y i : Fin n} {ρ τ : Fin n → ℕ} {σ : Fin n → Bool}
  {F : Type} [Field F] [DecidableEq F] {I : Type*} {X : Type}
variable {t t' : Book} {d₀ : Edit} {q : Anchor} {bit : Bool}
open PriorityTree
variable {M : Board} {N T a₀ b₀ : ℕ} {b₁ : Bool} {K₁ : Finset (Fin n)}
variable {R₀ : Result} {U₀ V₀ : Finset (Fin n)} {z₀ : ℕ}

def Barrier (t : Book) (A : Finset (Fin n)) (a b : ℕ) :=
  b ≤ tail t ∧ (b = tail t ∨ ∃ i ∈ A, a ≤ key t i ∧ b = key t i) ∧
    ∀ i ∈ A, a ≤ key t i → b ≤ key t i

def nextKey (t : Book) (q : Result) :=
  if q.2.2.1 then loc t.1.1 q.2.2.2 else tail t

theorem Shows.barrier (d : Shows H S t σ A ρ)
    (v : B ⊆ A) (q : Reply t.1.1.1 (B.image (handle t)) a R₀) :
    Barrier t B a (nextKey t R₀) := by
  rw [nextKey]
  split
  next g =>
    obtain ⟨r,h,m⟩ := q.found g
    obtain ⟨i,b,e⟩ := mem_image.mp r
    rw [← e] at h m ⊢
    exact ⟨(d.stop i (v b)).le,.inr ⟨i,b,h,rfl⟩,fun j u => m _ (mem_image_of_mem _ u)⟩
  next g =>
    refine ⟨le_rfl,.inl rfl,fun j u l => ?_⟩
    exact (l.not_gt (q.missed (by simpa using g) _ (mem_image_of_mem _ u))).elim

theorem Barrier.empty (t : Book) (a : ℕ) : Barrier t (∅ : Finset (Fin n)) a (tail t) :=
  ⟨le_rfl,.inl rfl,by simp⟩

theorem Barrier.join (h : Barrier t B a b) (l : Barrier t E a j) :
    Barrier t (B ∪ E) a (min b j) := by
  refine ⟨(min_le_left ..).trans h.1,?_,?_⟩
  · rcases le_total b j with v|v
    · rw [min_eq_left v]
      exact h.2.1.imp_right (by rintro ⟨i,r,e⟩;exact ⟨i,mem_union_left _ r,e⟩)
    rw [min_eq_right v]
    exact l.2.1.imp_right (by rintro ⟨i,r,e⟩;exact ⟨i,mem_union_right _ r,e⟩)
  intro i r e
  rcases mem_union.mp r with r|r
  · exact (min_le_left ..).trans (h.2.2 _ r e)
  exact (min_le_right ..).trans (l.2.2 _ r e)

/-! Interpret the first matching physical location as the right endpoint of the maximal skippable interval in old ranks. -/
def StopsAt (H : ℕ) (t : Book) (A B : Finset (Fin n)) (ρ : Fin n → ℕ)
    (N T r b : ℕ) :=
  N ≤ r ∧ r ≤ T ∧ Cut H t A ρ r b ∧
  (∀ i ∈ B, N ≤ ρ i → r ≤ ρ i) ∧
  ((r = T ∧ b = tail t) ∨ ∃ i ∈ B, r = ρ i ∧ b = key t i)

theorem Shows.stops_at (d : Shows H S t σ A ρ)
    (h : Cut H t A ρ N a) (v : B ⊆ A) (q : Barrier t B a b)
    (l : N ≤ T) (u : ∀ i ∈ A, ρ i < T) :
    ∃ r, StopsAt H t A B ρ N T r b := by
  rcases q.2.1 with y|⟨i,z,m,rfl⟩
  · subst b
    refine ⟨T,l,le_rfl,d.cut_last u,?_,.inl ⟨rfl,rfl⟩⟩
    intro i r s
    have a := q.2.2 i r (not_lt.mp fun e => s.not_gt ((h.2 i (v r)).mp e))
    exact ((d.stop i (v r)).not_ge a).elim
  refine ⟨ρ i,not_lt.mp (fun e => m.not_gt ((h.2 i (v z)).mpr e)),
    (u _ (v z)).le,d.cut_here (v z),?_,.inr ⟨i,z,rfl,rfl⟩⟩
  intro j e w
  have k := q.2.2 j e (not_lt.mp fun l => w.not_gt ((h.2 j (v e)).mp l))
  exact not_lt.mp (fun y => k.not_gt ((d.order j (v e) i (v z)).mpr y))

/-! Three independent tests: a single marked position, all rows, or all columns. The latter two are enabled by the two nonempty watch-list bits. -/
section
variable {l₀ r₀ : Bool} {v₁ : X → ℕ} {t₁ : X → Book} {q₁ : X → Result} {l₁ : X → Bool}

def selectSide (A : Finset (Fin n)) (σ : Fin n → Bool) (side go : Bool) :=
  if go then A.filter fun i => σ i = side else ∅

def blocked (A K : Finset (Fin n)) (σ : Fin n → Bool) (l r : Bool) :=
  (K ∪ selectSide A σ true l) ∪ selectSide A σ false r

theorem blocked_iff : i ∈ blocked A K σ l₀ r₀ ↔
    i ∈ K ∨ (i ∈ A ∧ (if σ i then l₀ else r₀) = true) := by
  cases h : σ i <;> cases l₀ <;> cases r₀ <;> simp [blocked,selectSide,h]

theorem blocked_sub (h : K ⊆ A) : blocked A K σ l₀ r₀ ⊆ A := by
  intro i q
  exact (blocked_iff.mp q).elim (@h i) And.left

def enabled (t : Book) (l : Bool) (z : Result) :=
  if l then nextKey t z else tail t

theorem Shows.side_barrier (d : Shows H S t σ A ρ)
    (h : Reply t.1.1.1 (subsetAt t A σ bit) a R₀) (l : Bool) :
    Barrier t (selectSide A σ bit l) a (enabled t l R₀) := by
  cases l
  · exact Barrier.empty .. 
  exact d.barrier (filter_subset _ _) h

/-! The first blocked position and the two side tests use the same old order file. No rank-sized mask is built for a whole side. -/
def overlay (t : Book) (M : Board) : Panel :=
  (t.1.1.1,t.1.1.2.1,t.1.1.2.2.1,M)

def blocksAt (H : ℕ) (t : Book) (K : Finset (Fin n)) (M : Board) :=
  Keeps H t.1.1.1 (K.image (handle t)) M

def firstBlock (H : ℕ) (t : Book) (M : Board) (a : ℕ) (l r : Bool) :=
  let q := inspect H (overlay t M) a
  min (min (nextKey t q.2.2) (enabled t l q.1)) (enabled t r q.2.1)

theorem Shows.mask_view (d : Shows H S t σ A ρ)
    (q : blocksAt H t K M) (h : K ⊆ A) :
    Holds H (range t.1.2) S (subsetAt t A σ true) (subsetAt t A σ false)
      (K.image (handle t)) (overlay t M) := by
  refine ⟨d.view.file,d.view.left,d.view.right,?_,d.view.leftIndex,d.view.rightIndex,q⟩
  intro j l
  obtain ⟨i,e,rfl⟩ := mem_image.mp l
  exact d.valid _ (h e)

theorem Shows.first_block (d : Shows H S t σ A ρ)
    (q : blocksAt H t K M) (h : K ⊆ A) (e : Cut H t A ρ N a)
    (l : N ≤ T) (u : ∀ i ∈ A, ρ i < T) (r s : Bool) :
    ∃ j, StopsAt H t A (blocked A K σ r s) ρ N T j (firstBlock H t M a r s) := by
  have g := (d.mask_view q h).inspect e.1
  have p := d.barrier h g.2.2
  have i := d.side_barrier (bit:=true) g.1 r
  have j := d.side_barrier (bit:=false) g.2.1 s
  exact d.stops_at e (blocked_sub h) ((p.join i).join j) l u

/-! Find the first obstructed rank in a number of elementary operations proportional to tree height, independent of the skipped interval length. -/
abbrev Gate := (ℕ × Book) × Board × ℕ × Bool × Bool

def halt (v : Gate) := firstBlock v.1.1 v.1.2 v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2

theorem fixed_nextKey (u : Fixed F t₁) (p : Fixed F q₁) :
    Fixed F (fun x => nextKey (t₁ x) (q₁ x)) :=
  let v := u.fst.fst.fst.snd.fst
  p.snd.snd.fst.branch (v.get p.snd.snd.snd) (v.get (.num 0))

theorem fixed_enabled (u : Fixed F t₁) (p : Fixed F q₁) (l : Fixed F l₁) :
    Fixed F (fun x => enabled (t₁ x) (l₁ x) (q₁ x)) :=
  l.branch (fixed_nextKey u p) (u.fst.fst.fst.snd.fst.get (.num 0))

theorem rank_min {x y : X → ℕ} (p : Fixed F x) (q : Fixed F y) :
    Fixed F (fun s => min (x s) (y s)) :=
  ((p.lt q).by_test p q).congr fun _ => by split <;> omega

theorem paid_halt (F : Type) [Field F] [DecidableEq F] :
    Paid F id halt (fun x => (access x.1.1:ℝ)) := by
  have v := Fixed.var (F:=F) (X:=Gate)
  have g := v.fst.snd.fst.fst
  have m := g.fst.pair (g.snd.fst.pair (g.snd.snd.fst.pair v.snd.fst))
  have q := paid_inspect v.fst.fst m v.snd.snd.fst id
  have r := Fixed.var (F:=F) (X:=Gate × Triple)
  have t := r.fst.fst.snd
  have l := r.fst.snd.snd.snd
  exact (Paid.input.pair q).thenFixed
    (rank_min (rank_min (fixed_nextKey t r.snd.snd.snd)
      (fixed_enabled t r.snd.fst l.fst)) (fixed_enabled t r.snd.snd.fst l.snd))
    (access_budget _)

/-! Each alarm or newly admitted reservation marks its endpoints separately. Repeated marking is idempotent at the level of represented sets. -/
section

def mark (H : ℕ) (t : Book) (M : Board) (i : ℕ) :=
  setAt H t.1.1.1 M (t.2.1 i) true

theorem blocks_start (H : ℕ) (t : Book) :
    blocksAt H t (∅ : Finset (Fin n)) clear := by
  rw [blocksAt,image_empty]
  exact Keeps.empty ..

theorem Shows.marked (d : Shows H S t σ A ρ)
    (q : blocksAt H t K M) (h : K ⊆ A) (v : i ∈ A) :
    blocksAt H t (insert i K) (mark H t M i.val) := by
  have r := (d.mask_view q h).keys
  have z := d.view.file.set r q (d.valid i v) true
  rw [blocksAt,image_insert]
  exact z

variable {M₁ : X → Board} {i₁ : X → ℕ}
theorem paid_mark (v : Fixed F v₁) (t : Fixed F t₁) (m : Fixed F M₁) (i : Fixed F i₁)
    (x : I → X) :
    Paid F x (fun j => mark (v₁ (x j)) (t₁ (x j)) (M₁ (x j)) (i₁ (x j)))
      (fun j => (access (v₁ (x j)):ℝ)) :=
  paid_set_board v m (t.fst.fst.fst.snd.fst.get (t.snd.fst.get i)) (.bit true) x

end

end

end NR53.OrderTree.Log
