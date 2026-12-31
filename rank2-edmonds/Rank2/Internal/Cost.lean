import Rank2.Internal.Scan
import Rank2.InverseHeight

/-! Runs with an entrywise height bound on their output.
The bound includes fields stored in arrays and passed by reference. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal
open Code Run

variable {A B D E : Wire} {I J K : Type} [Field K] [DecidableEq K]
    {x : A K} {y : B K} {z : D K} {w w' h h' W H : ℕ} {g : Gauge K}

structure Cost (g : Gauge K) (p : Code A B) (x : A K) (y : B K) (w h : ℕ) : Prop where
  run : Meets (p.run (height g) x) y w h
  low : Low g h B y

namespace Cost
variable {p : Code A B} {q : Code B D}

theorem weaken (hp : Cost g p x y w h) (hw : w ≤ W) (hh : h ≤ H) :
    Cost g p x y W H := ⟨hp.run.weaken hw hh,hp.low.mono hh⟩

theorem value (hp : Cost g p x y w h) : val p x = y :=
  ((p.run_same _ _ x).1.symm.trans hp.run.1)

theorem arg (hx : Low g h A x) : Cost g (.arg : Code A A) x x 0 h :=
  ⟨⟨rfl,le_rfl,Nat.zero_le _⟩,hx⟩

theorem fst (hy : Low g h B y) (z : D K) :
    Cost g (.fst : Code (Both B D) B) (y,z) y 0 h :=
  ⟨⟨rfl,le_rfl,Nat.zero_le _⟩,hy⟩

theorem snd (x : A K) (hy : Low g h B y) :
    Cost g (.snd : Code (Both A B) B) (x,y) y 0 h :=
  ⟨⟨rfl,le_rfl,Nat.zero_le _⟩,hy⟩

theorem left {p : Code A (Both B D)} (hp : Cost g p x (y,z) w h) :
    Cost g (p.seq .fst) x y w h := by
  have hh : Low g h B y := hp.low.1
  exact ⟨(seq_meets hp.run (fst hh z).run).weaken (by omega) (max_le le_rfl le_rfl),hh⟩

theorem right {p : Code A (Both B D)} (hp : Cost g p x (y,z) w h) :
    Cost g (p.seq .snd) x z w h := by
  have hh : Low g h D z := hp.low.2
  exact ⟨(seq_meets hp.run (snd y hh).run).weaken (by omega) (max_le le_rfl le_rfl),hh⟩

theorem seq (hp : Cost g p x y w h) (hq : Cost g q y z w' h') :
    Cost g (p.seq q) x z (w+w') (max h h') :=
  ⟨seq_meets hp.run hq.run,hq.low.mono (le_max_right _ _)⟩

theorem keep {q : Code (Both A B) D} (hp : Cost g p x y w h) (hq : Cost g q (x,y) z w' h') :
    Cost g (p.keep q) x z (w+w') (max h h') :=
  ⟨keep_meets hp.run hq.run,hq.low.mono (le_max_right _ _)⟩

theorem pair {q : Code A D} (hp : Cost g p x y w h) (hq : Cost g q x z w' h') :
    Cost g (p.pair q) x (y,z) (w+w') (max h h') :=
  ⟨pair_meets hp.run hq.run,hp.low.mono (le_max_left _ _),hq.low.mono (le_max_right _ _)⟩

theorem cond {t : Code A Flag} {q : Code A B} {f : Bool} (ht : Cost g t x f w h)
    (he : Cost g (if f then p else q) x y w' h') :
    Cost g (.cond t p q) x y (w+(1+w')) (max h h') :=
  ⟨cond_meets ht.run he.run,he.low.mono (le_max_right _ _)⟩

theorem static (p : Code A B) (hx : Low g h A x) :
    Cost g p x (val p x) (cap p) (cap p*(h+1)) := by
  have hq := cap_ok p hx
  refine ⟨hq.meets,?_⟩
  have he := hq.out
  rw [hq.meets.1] at he
  exact he

theorem fixed (hp : Cost g p x y w h) (q : Code B D) :
    Cost g (p.seq q) x (val q y) (w+cap q) (max h (cap q*(h+1))) :=
  hp.seq (static q hp.low)

theorem addr (g : Gauge K) (x : A K) [Fintype I] (i : I) :
    Cost g (.addr i) x i 1 0 := ⟨⟨rfl,le_rfl,le_rfl⟩,trivial⟩

theorem flag (g : Gauge K) (x : A K) (f : Bool) :
    Cost g (.flag f) x f 1 0 := ⟨⟨rfl,le_rfl,le_rfl⟩,trivial⟩

theorem read {p : Code A (Table I B)} {q : Code A (Addr I)} {i : I} {v : I → B K}
    (hp : Cost g p x v w h) (hq : Cost g q x i w' h') :
    Cost g (p.read q) x (v i) (w+(w'+1)) (max h h') := by
  have hv : Low g h B (v i) := hp.low i
  refine ⟨?_,hv.mono (le_max_left _ _)⟩
  simp only [Code.run,Meets,bind_val,bind_work,bind_peak,hp.run.1,hq.run.1,
    Run.step,true_and,Nat.max_zero]
  exact ⟨Nat.add_le_add hp.run.2.1 (Nat.add_le_add_right hq.run.2.1 _),
    max_le_max hp.run.2.2 hq.run.2.2⟩

theorem get [Fintype I] {p : Code A (Table I B)} {v : I → B K}
    (hp : Cost g p x v w h) (i : I) :
    Cost g (p.atIdx i) x (v i) (w+2) h :=
  ⟨atIdx_meets _ hp.run,hp.low i⟩

theorem table [Fintype I] {p : I → Code A B} {v : I → B K}
    (hp : ∀ i, Cost g (p i) x (v i) w h) :
    Cost g (.tab p) x v (Fintype.card I*(w+2)) h :=
  ⟨Code.tab_meets (fun i => (hp i).run),fun i => (hp i).low⟩

theorem matrix [Fintype I] [Fintype J] {p : I → J → Code A Scalar} {M : Matrix I J K}
    (hp : ∀ i j, Cost g (p i j) x (M i j) w h) :
    Cost g (.matrix p) x M (Code.matCost (Fintype.card I) (Fintype.card J) w) h :=
  table (fun i => table (fun j => hp i j))

end Cost
end Rank2.Internal
