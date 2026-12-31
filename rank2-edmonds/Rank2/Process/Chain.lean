import Rank2.Process.Basic
import Rank2.Forest.Retain

/-! Adapters for existing fragments, raw instructions and saved registers. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Local
open Forest Run
variable {A B C W : Wire} {K : Type} [Field K] [DecidableEq K] {g : Gauge K}
    {I J : Type*} {V : I → Wire} {U : J → Wire}
    {x : A K} {y : B K} {z : C K}
    {p : Flow A V} {q : Flow B U} {P P' : ∀ i, V i K → ℝ → Prop}
    {Q : ∀ j, U j K → ℝ → Prop} {w b h t : ℕ} {r s : ℝ}

theorem Under.before {a : Code A B} {q : Code B C} {R : C K → Prop}
    (hq : Under g q y R (r-w) h) (ha : Meets (a.run (height g) x) y w b) :
    Under g (.seq a q) x R r (max b h) := by
  obtain ⟨u,hu,z,hz,hp⟩ := hq
  exact ⟨w+u,by push_cast;linarith,z,Code.seq_meets ha hz,hp⟩

theorem Under.start {a : Code A B} {q : Code B C} {R : C K → Prop}
    (hq : Under g q y R r h) (ha : Meets (a.run (height g) x) y 0 0) :
    Under g (.seq a q) x R r h := by
  obtain ⟨u,hu,z,hz,hp⟩ := hq
  exact ⟨u,hu,z,(Code.seq_meets ha hz).weaken (by omega) (by omega),hp⟩

def takeFlow {L : Type} (p : Large.Flow A B L) : Flow A (fun _ : L => B) :=
  fun _ _ _ k => p.compile k

namespace Pays
theorem take {L : Type} {p : Large.Flow A B L} {i : L} {P : L → B K → ℝ → Prop}
    (hp : Large.Flow.Holds p (height g) x y i w h) (hi : P i y w) :
    Pays g (takeFlow p) x P h := by
  intro W C no k e R r t hk
  obtain ⟨u,hu,z,hz,hz'⟩ := hk _ _ _ hi
  exact ⟨w+u,by push_cast;linarith,z,hp e k hz,hz'⟩

theorem after {a : Code B A} (hp : Pays g p x P h)
    (ha : Meets (a.run (height g) y) x w b) :
    Pays g (Flow.after a p) y (fun i z c => ∃ t, P i z t ∧ c = w+t) (max b h) := by
  intro W C no k e R r t hk
  have hl : Meets ((Code.pair .fst (.seq .snd a)).run (height g) (e,y)) (e,x) w b := by
    simpa [Code.run,Run.bind,Run.pure,Meets] using ha
  rw [max_assoc]
  apply Under.before _ hl
  apply hp W C no k e R _ _
  intro i z c ht
  exact (hk i z _ ⟨c,ht,rfl⟩).weaken (by linarith) le_rfl

theorem retain (hp : Pays g p x P h) :
    Pays g p.retain x (fun i z c => z.1 = x ∧ P i z.2 c) h := by
  intro W C no k e R r t hk
  let l := fun i : I => Code.seq
    (.pair (.seq .fst .fst) (.pair (.seq .fst .snd) .snd) :
      Code (Both (Both W A) (V i)) (Both W (Both A (V i)))) (k i)
  have hl : Under g (p (Both W A) C (.seq .fst no) l) ((e,x),x) R r (max h t) := by
    apply hp _ _ _ _ _ _ _ _
    intro i z c hi
    have he : Meets ((.pair (.seq .fst .fst) (.pair (.seq .fst .snd) .snd) :
        Code (Both (Both W A) (V i)) (Both W (Both A (V i)))).run
        (height g) ((e,x),z)) (e,x,z) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
    exact (hk i (x,z) c ⟨rfl,hi⟩).start he
  have he : Meets ((.pair (.pair .fst (.seq .snd .arg)) .snd :
      Code (Both W A) (Both (Both W A) A)).run (height g) (e,x)) ((e,x),x) 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  exact hl.start he

theorem output (hp : Pays g p x P h) {W B : Wire} {e : W K} {no : Code W B}
    {k : ∀ i, Code (Both W (V i)) B} {R : B K → Prop}
    (hk : ∀ i y c, P i y c → Under g (k i) (e,y) R (w-c) b) :
    Runs g (p W B no k) (e,x) R w (max h b) :=
  (hp W B no k e R _ b hk).runs
end Pays
end Rank2.Local
