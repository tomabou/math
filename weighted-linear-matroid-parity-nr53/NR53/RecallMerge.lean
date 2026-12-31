import NR53.RecallMinimum
import NR53.RecallLabels

/-! Discard contacts at or after the first new active axis of the target part. The cutoff is applied only after the minimum is found. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve.Recall
open Finset Matrix Skew Skew.Hubs Skew.Hubs.Delayed Skew.Hubs.Guide Classical
variable {F X : Type} [Field F] [DecidableEq F] {J : Type*} {T : J → ℝ}
  {n m k i j s t l : ℕ}

section

def limit (k : ℕ) (u : Label) := if u.1 < k then u else none
def Below (k : ℕ) (P : Label → Prop) (u : Label) := P u ∧ u.1 < k
variable {P Q : Label → Prop} {u v : Label}

theorem MinOf.below (h : MinOf P u) (k : ℕ) : MinOf (Below k P) (limit k u) := by
  rcases h with ⟨rfl,h⟩|⟨p,b,h⟩
  · exact .inl ⟨by simp [limit],fun y d => h y d.1⟩
  unfold limit
  split
  next l => exact .inr ⟨⟨p,l⟩,b,fun y e => h y e.1⟩
  next l => exact .inl ⟨rfl,fun y e => l ((h y e.1).trans_lt e.2)⟩

theorem MinOf.left (h : MinOf P u) (e : MinOf Q v) (p : P u) (t : u.1 < k) :
    MinOf (Below k (fun y => P y ∨ Q y)) (sooner u v) := by
  have z := h.split e
  rcases z with ⟨_,g⟩|⟨v',b,d⟩
  · exact (g u (.inl p)).elim
  exact .inr ⟨⟨v',(d u (.inl p)).trans_lt t⟩,b,fun y e => d _ e.1⟩

theorem MinOf.right (h : MinOf Q v) (p : ∀ y, P y → k ≤ y.1) :
    MinOf (Below k (fun y => P y ∨ Q y)) (limit k v) := by
  apply (h.below k).transfer
  intro y
  unfold Below
  exact and_congr_left fun t => or_iff_right (fun e => t.not_ge (p _ e)) |>.symm

theorem MinOf.of_hit (h : MinOf P u) (a : P v) :
    P u ∧ 0 < u.1 ∧ u.1 ≤ v.1 := by
  rcases h with ⟨_,d⟩|⟨p,q,r⟩
  · exact (d _ a).elim
  exact ⟨p,q,r _ a⟩

theorem MinOf.change (h : MinOf P u)
    (e : ∀ r, P r → ∃ v, Q v ∧ v.1 ≤ r.1)
    (b : ∀ r, Q r → ∃ v, P v ∧ v.1 ≤ r.1)
    (a : ∀ r v, P r → Q v → v.1 = r.1 → v = r) :
    MinOf Q u := by
  rcases h with ⟨rfl,d⟩|⟨p,l,t⟩
  · exact .inl ⟨rfl,fun y d' => let ⟨v,f,_⟩ := b y d'; d _ f⟩
  have r (y) (d : Q y) : u.1 ≤ y.1 :=
    let ⟨v,f,k⟩ := b y d; (t _ f).trans k
  obtain ⟨v,f,k⟩ := e _ p
  exact .inr ⟨a _ _ p f (k.antisymm (r _ f)) ▸ f,l,r⟩

end

/-! For a selected passive axis, the original first time precedes the cutoff even after normalization. Unselected axes above the priority threshold need only the insertion probes. -/
section
variable {U H : Type} [Fintype U] [Fintype H] {D : Family F (Fin n) U} {R : Hubs D H}
  {E : R.Resolution} {g : Guide E} {M : Table F H (Fin n)} {L : Posted F (Fin n)}
  {σ : Fin n → ℕ} {a b c : Fin n} {v : Delayed.Desk F H (Fin n)}
  {z : Office F} {u w : Label}

def Answer (h : Guide E) (L : Posted F (Fin n)) (σ : Fin n → ℕ)
    (a b : Fin n) (u : Label) :=
  MinOf (Below (tag h L σ b).1 (Hits h L σ a)) u

theorem normalize_min (s : Closed E M L σ)
    (p : MinOf (Below k (Combined g L σ a)) u) : MinOf (Below k (Hits g L σ a)) u := by
  refine p.change ?_ ?_ (fun _ _ r t => tag_eq s g r.1 t.1)
  · rintro r ⟨q,l⟩
    obtain ⟨y,d,b⟩ := to_hits s g q
    exact ⟨y,⟨d,b.trans_lt l⟩,b⟩
  · rintro r ⟨q,l⟩
    obtain ⟨y,d,b⟩ := from_hits s g q
    exact ⟨y,⟨d,b.trans_lt l⟩,b⟩

theorem combine_old (p : Implements R z k v) (s : Closed E v.M v.L v.order)
    (e : g.velocity a = 1) (d : Chosen g v.M a)
    (f : g.active b) (r : g.point b = g.point a)
    (q : MinOf (Extras g v.L v.order a) w) :
    let y := mainLabel n (v.M (R.ofAxis a)).time z.1.2.1
    Answer g v.L v.order a b (sooner y w) ∧ (sooner y w).2 ≠ 0 := by
  have t : v.M (R.ofAxis b) = v.M (R.ofAxis a) := by
    by_cases h : E.full (R.ofAxis a)
    · exact (s.contains (s.living g f) ((E.same (g.group.mp r)).mpr h)
        (by
          have q : E.row (R.ofAxis a) (g.point a) ≠ 0 := g.atPin h
          rw [(passive_data e).2.2.1 h] at q
          rw [E.agree (g.group.mp r)]
          exact q)).symm
    rw [E.singleton (g.group.mp r.symm) h]
  have y := s.living g f
  have h := s.new_first g f n Fin.val
  rw [t] at y h
  have l := s.chosen_first g e y d
  obtain ⟨a₀,b₀,c₀,d₀⟩ := primary_label (z:=z) (v:=v) p.writes l
  have j := (MinOf.primary p s e y d).left q a₀ (k:=(tag g v.L v.order b).1)
    (c₀.trans_lt (by simp [tag,slot,h]))
  have x := normalize_min (g:=g) (a:=a) s j
  refine ⟨x,?_⟩
  have z' := (MinOf.primary p s e y d).split q
  have y' := (z'.of_hit (.inl a₀)).1
  rcases y' with (⟨_,a⟩|⟨_,_,_,a⟩)|⟨_,_,a⟩ <;>
    rw [a] <;> exact Nat.succ_ne_zero _

theorem combine_new (s : Closed E M L σ)
    (q : MinOf (Extras g L σ a) w)
    (e : ∀ y, Primary D L σ a y → (tag g L σ b).1 ≤ y.1) :
    Answer g L σ a b (limit (tag g L σ b).1 w) :=
  normalize_min s (q.right e)

end

end NR53.Reserve.Recall
