import Rank2.Forest.PathCode
import Rank2.GridCode

/-! Joint arithmetic, work and height rules for sparse forest queries. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Code Run

variable {A B : Wire} {K I : Type} [Field K] [DecidableEq K]
    {w w' u v : ℕ} {d : K} {g : Gauge K} {p q : Code A Scalar} {x : A K} {a b : K}

structure Gives (g : Gauge K) (p : Code A Scalar) (x : A K) (v : K) (w b : ℕ) : Prop where
  meets : Meets (p.run (height g) x) v w b
  small : height g v ≤ b

omit [DecidableEq K] in
theorem height_mul (ha : height g a ≤ u) (hb : height g b ≤ v) :
    height g (a*b) ≤ u+v+2 := by
  obtain ⟨_,ha⟩ := Fits.of_height ha
  obtain ⟨_,hb⟩ := Fits.of_height hb
  exact (ha.mul hb).height_le

omit [DecidableEq K] in
theorem height_div (ha : height g a ≤ u) (hb : height g b ≤ v) :
    height g (a/b) ≤ u+v+2 := by
  obtain ⟨_,ha⟩ := Fits.of_height ha
  obtain ⟨_,hb⟩ := Fits.of_height hb
  obtain ⟨_,hc⟩ := ha.div hb
  exact hc.height_le

namespace Gives

theorem of_computes (hp : Computes g p x a w d u) : Gives g p x a w (u+2) :=
  ⟨hp.1,hp.2.height_le⟩

theorem weaken (hp : Gives g p x a w u) (hw : w ≤ w') (hu : u ≤ v) :
    Gives g p x a w' v := ⟨hp.meets.weaken hw hu,hp.small.trans hu⟩

theorem seq {r : Code B A} {z : B K}
    (hr : Meets (r.run (height g) z) x w' v) (hp : Gives g p x a w u) :
    Gives g (r.seq p) z a (w'+w) (max v u) :=
  ⟨seq_meets hr hp.meets,hp.small.trans (le_max_right _ _)⟩

theorem zero (g : Gauge K) (x : A K) : Gives g (.lit false) x 0 1 2 :=
  ⟨⟨rfl,le_rfl,height_zero g⟩,height_zero g⟩

theorem one (g : Gauge K) (x : A K) : Gives g (.lit true) x 1 1 2 :=
  ⟨⟨rfl,le_rfl,height_one g⟩,height_one g⟩

theorem mul (hp : Gives g p x a w u) (hq : Gives g q x b w' v) :
    Gives g (.mul p q) x (a*b) (w+(w'+1)) (u+v+2) :=
  ⟨op_meets .mul hp.meets hq.meets (by omega) (by omega) (height_mul hp.small hq.small),
    height_mul hp.small hq.small⟩

theorem add (hp : Gives g p x a w u) (hq : Gives g q x b w' v) :
    Gives g (.add p q) x (a+b) (w+(w'+1)) (u+v+3) :=
  ⟨op_meets .add hp.meets hq.meets (by omega) (by omega) (height_add hp.small hq.small),
    height_add hp.small hq.small⟩

theorem sub (hp : Gives g p x a w u) (hq : Gives g q x b w' v) :
    Gives g (.sub p q) x (a-b) (w+(w'+1)) (u+v+3) :=
  ⟨op_meets .sub hp.meets hq.meets (by omega) (by omega) (height_sub hp.small hq.small),
    height_sub hp.small hq.small⟩

theorem divide (hp : Gives g p x a w u) (hq : Gives g q x b w' v) :
    Gives g (.divide p q) x (a/b) (w+(w'+2)) (u+v+2) := by
  have eq : Arith.div.eval a b = a/b := by by_cases h : b = 0 <;> simp [Arith.eval,h]
  have hb := height_div hp.small hq.small
  refine ⟨?_,hb⟩
  rw [← eq]
  exact op_meets .div hp.meets hq.meets (by omega) (by omega) (eq ▸ hb)

theorem test (hp : Gives g p x a w u) :
    Meets ((isZero p).run (height g) x) (decide (a = 0)) (w+1) u := by
  simp only [run,Meets,bind_val,bind_work,bind_peak,hp.meets.1,step,
    true_and,Nat.max_zero]
  exact ⟨Nat.add_le_add_right hp.meets.2.1 _,hp.meets.2.2⟩

theorem sumList {f : I → Code A Scalar} {t : I → K}
    (hf : ∀ i, Gives g (f i) x (t i) w u) (l : List I) :
    Gives g (Code.sumList f l) x (l.map t).sum (l.length*(w+1)+1) (l.length*(u+3)+2) := by
  induction l with
  | nil => simpa [Code.sumList] using zero g x
  | cons i l ih =>
    rw [Code.sumList,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.succ_mul]
    exact ((hf i).add ih).weaken (by omega) (by omega)

theorem sumF [Fintype I] {f : I → Code A Scalar} {t : I → K}
    (hf : ∀ i, Gives g (f i) x (t i) w u) :
    Gives g (Code.sumF f) x (∑ i, t i) (Fintype.card I*(w+1)+1) (Fintype.card I*(u+3)+2) := by
  simpa [Code.sumF] using sumList hf Finset.univ.toList

end Gives

def bothTrue (p q : Code A Flag) : Code A Flag := .cond p q (.flag false)

theorem bothTrue_meets {p q : Code A Flag} {a b : Bool}
    (hp : Meets (p.run (height g) x) a w u) (hq : Meets (q.run (height g) x) b w' v) :
    Meets ((bothTrue p q).run (height g) x) (a && b) (w+(w'+2)) (max u v) := by
  have hc : Meets ((if a then q else Code.flag false).run (height g) x) (a && b) (1+w') v := by
    cases a
    · simp [run,Meets,step]
    · exact hq.weaken (by omega) le_rfl
  exact (cond_meets hp hc).weaken (by omega) le_rfl

end Rank2.Forest
