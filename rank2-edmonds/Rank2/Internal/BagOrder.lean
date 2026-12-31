import Rank2.Internal.BagChase

/-! Two anchors suffice to obtain one refinement layer.  Only the
layer and its numerical cost are exposed to subsequent passes. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Bag
open Set Cut
open scoped Classical
variable {m : ℕ} {D : Fin m → Fin m → Prop}
    {K : Type} [Field K] [DecidableEq K] {g : Gauge K} {o x y : Fin m}

def runClimb (o : Fin m) : ℕ → Code (Track m) (Track m)
  | 0 => identity m
  | n+1 => .keep (runClimb o n) (.tab fun i =>
      let j : SelectV (Both (Track m) (Track m)) m := .atIdx .fst i
      .cond ((j.pair (.addr o)).seq (Bridge.Scene.same m)) (.addr i) (.read .snd j))

theorem runClimb_ok (g : Gauge K) (o : Fin m) (f : Fin m → Fin m) (n : ℕ) :
    Cost g (runClimb o n) f (climb o f n) (m*3 + n*(m*21)) 12 := by
  induction n with
  | zero => exact (identity_ok g (D := Track m) f m).weaken (by simp) (by decide)
  | succ n ih =>
    rw [runClimb,Nat.succ_mul,← Nat.add_assoc]
    refine (ih.keep (tab_track (w := 19) (h := 12) ?_)).weaken le_rfl (by simp)
    intro i
    have h := (Cost.fst (D := Track m) (low_track g f) (climb o f n)).get i
    have a := Cost.addr g (A := Both (Track m) (Track m)) (f,climb o f n) o
    have b := Cost.snd (A := Track m) f (low_track g (climb o f n))
    simp only [climb]
    apply (Tests.equal h a).choose (w' := 3) (h' := 0)
    · intro e
      rw [ite_eq_left e]
      exact (Cost.addr g _ i).weaken (by decide) le_rfl
    · intro e
      rw [ite_eq_right e]
      exact b.read h

def runTop (P : Set (Fin m)) (o : Fin m) : Code (Track m) (Track m) :=
  .seq (runClimb o m) (.tab fun i => if i ∈ P then .atIdx .arg i else .addr i)

theorem runTop_ok (g : Gauge K) (P : Set (Fin m)) (o : Fin m) (f : Fin m → Fin m) :
    Cost g (runTop P o) f (top P o f m) (m*3 + m*(m*21) + m*4) 12 := by
  have a := low_track g (climb o f m)
  refine ((runClimb_ok g o f m).seq (tab_track (w := 2) (h := 0) ?_)).weaken le_rfl (by simp)
  intro i
  by_cases e : i ∈ P
  · simp only [top,ite_eq_left e]; exact (Cost.arg a).get i
  · simp only [top,ite_eq_right e]
    exact (Cost.addr g _ i).weaken (by decide) le_rfl

def initial (x y : Fin m) : Code (World (Edges m) m) (Request (Edges m) m) :=
  .pair .arg (.pair (.addr x) (.pair (emit _ {x,y}ᶜ) (emit _ {x,y})))

def owners (zero x y : Fin m) : Code (World (Edges m) m) (Track m) :=
  .seq (initial x y) (execute (probe m) zero m)

def ownerW (m : ℕ) := 1 + 6*m + (m+1)^2*(11*34+958)

theorem owners_ok (g : Gauge K) {zero : Fin m} (hz : zero.val = 0) (q : Graph D)
    (p : Priority (web q)) {σ : Fin m → Fin m} (hs : Ordered p σ)
    (ho : p.root = x) (y : Fin m) :
    ∃ f, Works p x {x,y}ᶜ f ∧
      Cost g (owners zero x y) (Cut.world (matrix D) p σ) f (ownerW m) 0 := by
  subst x
  have hq := probe_valid g q
  have hx : Pending (web q) {p.root,y}ᶜ {p.root,y} := by
    simpa only [compl_compl] using Pending.start (web q) {p.root,y}ᶜ
  obtain ⟨f,hf,hc⟩ := hq.execute hs hz m p.root _ _ (slots_le _) (by simp) (by simp) hx
  have hw := Bill.total (w := 34) (slots_le ({p.root,y}ᶜ : Set (Fin m)))
    (slots_le {p.root,y})
  have hl := hq.world p σ
  let z := Cut.world (D := Edges m) (K := K) (matrix D) p σ
  have hi := Cost.addr g (A := World (Edges m) m) z p.root
  have ha := emit_ok g (D := World (Edges m) m) z {p.root,y}ᶜ
  have hb := emit_ok g (D := World (Edges m) m) z {p.root,y}
  exact ⟨f,hf,(((Cost.arg hl).pair (hi.pair (ha.pair hb))).seq hc).weaken
    (by unfold ownerW; omega) (by simp)⟩

def solve (zero x y : Fin m) : Code (Edges m) (Track m) :=
  .keep (Queue.order x) (.seq (.pair .fst .arg) (.seq (owners zero x y) (runTop {x,y}ᶜ x)))

def solveW (m : ℕ) := Queue.traceW m m + (ownerW m + (m*3 + m*(m*21) + m*4))

theorem solve_ok (g : Gauge K) {zero : Fin m} (hz : zero.val = 0) (q : Graph D)
    (n : x ≠ y) :
    Yields g (solve zero x y) (matrix D) (Pieces D x y) (solveW m) 12 := by
  obtain ⟨p,σ,ho,hs,ht⟩ := Queue.order_ok g x (graph_linked q)
  obtain ⟨f,⟨B,hB⟩,hc⟩ := owners_ok g hz q p hs ho y
  have h₁ (i) : p.rank i < m := by
    obtain ⟨j,rfl⟩ := hs.surj i
    rw [hs j]; exact j.isLt
  have hm := low_adj g (web q)
  have h := Cost.fst (D := Both (Track m) (Track m)) hm (σ,p.parent)
  have hk := Cost.arg (A := Both (Edges m) (Both (Track m) (Track m))) (g := g)
    (h := 0) (x := (matrix D,σ,p.parent)) ⟨hm,ht.low⟩
  refine ⟨_,(ht.keep ((h.pair hk).seq (hc.seq (runTop_ok g _ _ _)))).weaken
    (by simp [solveW]) (by simp),?_⟩
  exact (tops hB h₁).pieces n

end Rank2.Internal.Bag

