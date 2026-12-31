import Rank2.Precision.Raw
import Rank2.Normal.Syntax

/-! A local bit-size certificate for every numerical value, including
unreduced results. Tests follow only their selected branch. The operands
and the values passed to continuations use the actual execution. -/
set_option autoImplicit false
namespace Rank2.Precision

inductive SmallTag (b : ℕ) : {ι : Type} → ι → Prop where
  | flag (c : Bool) : SmallTag b c
  | number {i : ℕ} : i.size ≤ b → SmallTag b i
  | index {r : ℕ} (i : Fin r) : r.size ≤ b → SmallTag b i

def Stored (b : ℕ) : (A : Wire) → A ℚ → Prop
  | .field, x => bits x ≤ b ∧ length x ≤ 2*b
  | .fixed _, x => SmallTag b x
  | .prod A B, x => Stored b A x.1 ∧ Stored b B x.2
  | .table _ A, x => ∀ i, Stored b A (x i)

theorem scalar {b : ℕ} {x : ℚ} (h : bits x ≤ b) : Stored b Scalar x :=
  ⟨h,by have := (lengths x).2; omega⟩

def Temporary (b : ℕ) (o : Arith) (x y : ℚ) : Prop :=
  let z := pair o x y
  z.2 ≠ 0 ∧ Rat.divInt z.1 z.2 = o.eval x y ∧
    z.1.natAbs.size ≤ 2*b+1 ∧ z.2.natAbs.size ≤ 2*b+1

theorem temporary {b : ℕ} {x y : ℚ} (hx : Stored b Scalar x)
    (hy : Stored b Scalar y) (o : Arith) : Temporary b o x y :=
  ⟨nonzero o x y,exact_value o x y,unreduced hx.1 hy.1 o⟩

/-- All values produced or read at the leaves of numerical subcomputations.
At composition nodes the induction lemma below also certifies the whole
output, including pairs and every cell of an array. -/
def Walk (b : ℕ) : {A B : Wire} → Code A B → A ℚ → Prop
  | _, B, .arg, x => Stored b B x
  | _, B, .fst, x => Stored b B x.1
  | _, B, .snd, x => Stored b B x.2
  | _, _, .seq p q, x => Walk b p x ∧ Walk b q (p.run bits x).val
  | _, _, .keep p q, x => Walk b p x ∧ Walk b q (x,(p.run bits x).val)
  | _, _, .pair p q, x => Walk b p x ∧ Walk b q x
  | _, _, .lit c, _ => Stored b Scalar (if c then 1 else 0)
  | _, _, .op o p q, x =>
    let u := (p.run bits x).val
    let v := (q.run bits x).val
    Walk b p x ∧ Walk b q x ∧ Temporary b o u v ∧ Stored b Scalar (o.eval u v)
  | _, _, .isZero p, x => Walk b p x
  | _, _, .flag c, _ => SmallTag b c
  | _, _, .cond t p q, x =>
    Walk b t x ∧ (if (t.run bits x).val then Walk b p x else Walk b q x)
  | _, _, .number i, _ => SmallTag b i
  | _, _, @Code.addr _ _ _ i, _ => SmallTag b i
  | _, B, .read p q, x =>
    Walk b p x ∧ Walk b q x ∧ Stored b B ((p.run bits x).val (q.run bits x).val)
  | _, _, @Code.tab _ _ _ _ p, x => ∀ i, Walk b (p i) x
  | _, _, _, _ => False

variable {A B : Wire} {n b : ℕ} {p : Code A B}

theorem sub_size {i : ℕ} (hi : i ≤ n) (hn : n.size ≤ b) : i.size ≤ b :=
  Nat.size_le.mpr (lt_of_le_of_lt hi (Nat.size_le.mp hn))

theorem walk (h : Normal.Simple n p) (hn : n.size ≤ b) {x : A ℚ}
    (hx : Stored b A x) (hp : (p.run bits x).peak ≤ b) :
    Walk b p x ∧ Stored b B (p.run bits x).val := by
  induction h with
  | arg => exact ⟨hx,hx⟩
  | fst => exact ⟨hx.1,hx.1⟩
  | snd => exact ⟨hx.2,hx.2⟩
  | seq _ _ ih jh =>
    rw [Code.run,Run.bind_peak,max_le_iff] at hp
    obtain ⟨hu,hv⟩ := ih hx hp.1
    obtain ⟨hw,hr⟩ := jh hv hp.2
    exact ⟨⟨hu,hw⟩,hr⟩
  | keep _ _ ih jh =>
    rw [Code.run,Run.bind_peak,max_le_iff] at hp
    obtain ⟨hu,hv⟩ := ih hx hp.1
    obtain ⟨hw,hr⟩ := jh ⟨hx,hv⟩ hp.2
    exact ⟨⟨hu,hw⟩,hr⟩
  | pair _ _ ih jh =>
    simp only [Code.run,Run.bind_peak,max_le_iff] at hp
    obtain ⟨hu,hv⟩ := ih hx hp.1
    obtain ⟨hw,hr⟩ := jh hx hp.2.1
    exact ⟨⟨hu,hw⟩,hv,hr⟩
  | lit c =>
    simp only [Code.run, Run.step] at hp
    exact ⟨scalar hp,scalar hp⟩
  | op o _ _ ih jh =>
    simp only [Code.run,Run.bind_peak,max_le_iff,Run.step] at hp
    obtain ⟨hu,hv⟩ := ih hx hp.1
    obtain ⟨hw,hr⟩ := jh hx hp.2.1
    exact ⟨⟨hu,hw,temporary hv hr o,scalar hp.2.2⟩,scalar hp.2.2⟩
  | @test A B t p q _ _ _ ih jh kh =>
    simp only [Walk,Code.run,Run.bind_peak,Run.bind_val,Run.step,
      Nat.zero_max,Nat.max_zero,max_le_iff] at hp ⊢
    have hu := (ih hx hp.1).1
    by_cases hc : (t.run bits x).val = 0 <;> simp only [decide_eq_true_eq,hc,↓reduceIte] at hp ⊢
    · obtain ⟨hw,hr⟩ := jh hx hp.2
      exact ⟨⟨hu,hw⟩,hr⟩
    · obtain ⟨hw,hr⟩ := kh hx hp.2
      exact ⟨⟨hu,hw⟩,hr⟩
  | flag c => exact ⟨SmallTag.flag c,SmallTag.flag c⟩
  | number hi => exact ⟨SmallTag.number (sub_size hi hn),SmallTag.number (sub_size hi hn)⟩
  | get i hi _ ih =>
    simp only [Code.atIdx,Code.run,Run.bind_peak,max_le_iff] at hp
    obtain ⟨hu,hv⟩ := ih hx hp.1
    exact ⟨⟨hu,SmallTag.index i (sub_size hi hn),hv i⟩,hv i⟩
  | cell _ ih =>
    rw [Code.run] at hp
    have hm := ih hx ((Finset.le_sup (f := fun i : Fin 1 => _) (Finset.mem_univ 0)).trans hp)
    exact ⟨fun _ => hm.1,fun _ => hm.2⟩
  | mask _ _ ih =>
    rw [Code.run] at hp
    have hm := fun i => ih i hx ((Finset.le_sup (Finset.mem_univ i)).trans hp)
    exact ⟨fun i => (hm i).1,fun i => (hm i).2⟩

end Rank2.Precision
