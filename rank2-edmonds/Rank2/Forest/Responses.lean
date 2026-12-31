import Rank2.Forest.Ballot
import Rank2.Forest.TotalTest

/-! Issuing every certified activation and exterior request. Both
searches together have linear total length in the number of vertices.
The small-case algorithm can process all of these requests at once. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Ballot
open Internal Circuit Duo Micro Code Run
open scoped Classical

structure Answers {m p : ℕ} {Y : Memory m p} (o : Ballot Y) where
  start : o.starts → Choice
  face : o.outside → Face m

variable {m p k d w h : ℕ} {K : Type} [Field K] {A : Wire}
    {Y : Memory m p} {o : Ballot Y} {r : Answers o}
    {C : Mid m K} {R : EntryTable m p K} {v u : Probe p K}
    {P : Board m p K} {g : Gauge K} {x : A K}
    {q : Reader A (Key m (Channel p) Unit)} {Z : Code A (Point d)} {z : Fin d → K}
    {hd : 15 ≤ d}

def vertex (o : Ballot Y) (i : o.starts) : Line m :=
  (i.val,(o.second i).coord)

def opener (o : Ballot Y) (i : o.starts) (k : Choice) :
    Request m (Channel p) Unit :=
  let a := (o.second i).pair
  awaken (o.vertex i) a.c a.i a.j k

def flanker (o : Ballot Y) (i : o.outside) (f : Face m) :
    Request m (Channel p) Unit :=
  Face.request Board.live (o.third i).pair.c f

def ready (o : Ballot Y) (hd : 15 ≤ d) (z : Fin d → K) (P : Board m p K)
    (r : Answers o) :=
  (∀ i, (o.opener i (r.start i)).Success hd z P) ∧
  (∀ i : o.outside, Badge.Exposed Y.forest.active (Y.forest.tree i.val) P hd z
    (o.third i).pair (r.face i))

def respond (o : Ballot Y) (hd : 15 ≤ d) (Z : Code A (Point d))
    (q : Reader A (Key m (Channel p) Unit)) : Select A (Answers o) :=
  (Flow.assured fun i => (o.second i).pair.wake hd Z q (o.vertex i)).bind fun r =>
    (Flow.assured fun i => (o.third i).pair.expose hd Z q (Y.forest.tree i.val)).bind fun f =>
      .label ⟨r,f⟩

def respondW (m w : ℕ) := m*Badge.wakeW w + facingW w m
def respondH (h : ℕ) := max (attemptH h 3) (facingH h)

theorem inactive (hp : Y.Prepared C R v) (ho : o.Valid k C R v u) (i : o.starts)
    (j : Channel p) : (Board.place C R v u).R (o.vertex i) j = 0 := by
  have h := hp.valid.zeroRight i.val (ho.second i).1 (o.second i).coord
  rw [show (Board.place C R v u).R (o.vertex i) j =
      probe (Board.place C R v u) j (o.vertex i) () from rfl,Board.mixture]
  simp [Matrix.mul_apply,vertex,h]

variable [DecidableEq K]

theorem responded (hp : Y.Prepared C R v) (ho : o.Valid k C R v u)
    (hd : 15 ≤ d) (hq : Supplies g q x (Board.place C R v u).read w h)
    (hZ : Cost g Z x z 0 h) (hz : Function.Injective z) (hw : 2 ≤ w) (hh : 2 ≤ h) :
    Selects g (o.respond hd Z q) x (o.ready hd z (Board.place C R v u))
      (respondW m w) (respondH h) := by
  have h₁ (i : o.starts) := Badge.wakes hd hq hZ hz hw hh (inactive hp ho i _)
    (ho.second i).2
  have h₂ (i : o.outside) :=
    Badge.faces hd hq hZ hz hw hh hp.valid.live (Y.cover.inside i.val)
      (hp.kept.edges i.val) (hp.screen ⟨i.val,(target.mp (ho.tested i.property)).1⟩)
      (ho.third i).1 (ho.third i).2.1 (if (o.third i).old then u else v) (ho.third i).2.2
  have ht := Selects.assured
    (F := fun i : o.starts => (o.second i).pair.wake hd Z q (o.vertex i))
    (U := fun i k => (o.opener i k).Success hd z (Board.place C R v u))
    (v := fun _ => Badge.wakeW w) h₁
  have hu := Selects.assured
    (F := fun i : o.outside => (o.third i).pair.expose hd Z q (Y.forest.tree i.val))
    (U := fun i => Badge.Exposed Y.forest.active (Y.forest.tree i.val) (Board.place C R v u)
      hd z (o.third i).pair)
    (v := fun i => facingW w (count (Y.forest.set i.val))) h₂
  refine (ht.bind (v := facingW w m) (b := facingH h) ?_).weaken ?_ le_rfl
  · intro r hr
    refine (hu.map (R := o.ready hd z (Board.place C R v u)) (k := fun f => ⟨r,f⟩) (fun _ hf => ⟨hr,hf⟩)).weaken ?_ le_rfl
    unfold facingW
    rw [←Finset.sum_mul,←Finset.mul_sum]
    have he : (∑ i : o.outside, count (Y.forest.set i.val)) ≤ m :=
      total_count_le _ fun i j h => Y.cover.apart _ _ (fun e => h (Subtype.ext e))
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ he)
  · simp only [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ ho.price.1) _

end Rank2.Forest.Ballot
