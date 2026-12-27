import WLMI.History.Polynomial

/-!
# An unconditional estimate for fixed dimensions

Even if every step squares a previous value, the bit length is
linear in the magnitude part of the input. The constant here is
exponential in the time allowance. This is useful on the small branch,
where the allowance has an absolute bound.
-/
noncomputable section
namespace WLMI.History
open Twin WeightBits Setup

variable {k m n r b : ℕ} {s t u : WeightBits.State k} {x : V}

structure Double (s : WeightBits.State k) (n : ℕ) (t : WeightBits.State k) : Prop where
  growth : t.bound + 2 ≤ (s.bound + 2) * 2^n
  rescale : ∃ e j : ℕ, t.den = s.den * e ∧ e ≤ 2^j ∧ t.bound = s.bound + j

theorem Double.refl (s : WeightBits.State k) : Double s 0 s :=
  ⟨by simp,1,0,by simp⟩

theorem Double.trans (h : Double s m t) (g : Double t n u) : Double s (m+n) u := by
  refine ⟨?_,?_⟩
  · rw [pow_add,← mul_assoc]
    exact g.growth.trans (Nat.mul_le_mul_right _ h.growth)
  · obtain ⟨a,i,ha,hi,hi'⟩ := h.rescale
    obtain ⟨e,j,he,hj,hj'⟩ := g.rescale
    exact ⟨a*e,i+j,by rw [he,ha,Nat.mul_assoc],
      by rw [Nat.pow_add]; exact Nat.mul_le_mul hi hj,
      by rw [hj',hi',Nat.add_assoc]⟩

theorem Double.more (h : Double s n t) (hn : n ≤ m) : Double s m t :=
  ⟨h.growth.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hn)),h.rescale⟩

private theorem next_bound {f : ℕ → ℕ → Prop} {s : WeightBits.State k}
    (h : ∃ e, 0 < e ∧ e ≤ 2^s.bound ∧ f (s.den*e) (s.bound+(s.bound+2))) :
    ∃ t : WeightBits.State k, Double s 1 t ∧ f t.den t.bound := by
  obtain ⟨e,he,hk,hf⟩ := h
  have hle : e ≤ 2^(s.bound+2) := hk.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hd : s.den * e ≤ 2^(s.bound+(s.bound+2)) := by
    rw [Nat.pow_add]
    exact Nat.mul_le_mul s.small hle
  let t : WeightBits.State k := ⟨s.den*e,s.bound+(s.bound+2),Nat.mul_pos s.pos he,hd,
    s.base.trans (Nat.le_add_right ..)⟩
  exact ⟨t,⟨by dsimp [t]; omega,e,s.bound+2,rfl,hle,rfl⟩,hf⟩

private theorem guard_here (s : WeightBits.State k) {op : Instruction}
    (hx : Covered s.den s.bound x) : Guard s.bound op x := by
  have hr (z : V) (h : Covered s.den s.bound z) : RealHeight z.weight s.bound := by
    obtain ⟨q,e,hq⟩ := h.weight
    exact ⟨q,e,hq.height s.pos s.small⟩
  cases op <;> simp only [Guard] <;> try exact trivial
  case nmul => exact Or.inl hx.fst.natural
  case rtimes => exact Or.inl (hr _ hx.fst)
  case rinv => exact hr _ hx


def doubleWeight (k : ℕ) : Policy (WeightBits.State k) := { policy k with
  Ext := Double
  Safe := fun a _ => opPeak a ≤ 2^k
  refl := Double.refl
  trans := Double.trans
  more := Double.more
  mono := by
    intro s t n x h hx
    obtain ⟨e,j,hd,he,hb⟩ := h.rescale
    change Covered t.den t.bound x
    rw [hd,hb]
    exact Covered.scale hx he
  step := by
    intro s op x hx hs
    have ha := atom_static (a:=op) (k:=s.bound)
      (hs.trans (Nat.pow_le_pow_right (by decide) s.base))
    apply next_bound (f:=fun d b => Covered d b (op.apply x))
    exact WeightBits.step s.pos s.small hx ⟨ha,guard_here _ hx⟩ }

def doubleField (k : ℕ) : Policy (WeightBits.State k) := { fields k with
  Ext := Double
  Safe := fun _ _ => True
  refl := Double.refl
  trans := Double.trans
  more := Double.more
  mono := by
    intro s t n x h hx
    obtain ⟨e,j,hd,he,hb⟩ := h.rescale
    change FieldAt t.den t.bound x
    rw [hd,hb]
    exact FieldAt.change hx fun ha => ha.scale he
  step := by
    intro s op x hx _
    change FieldAt s.den s.bound x at hx
    apply next_bound (f:=fun d b => FieldAt d b (op.apply x))
    apply field_step s.small hx
    cases op <;> simp only [Local] <;> try exact trivial
    case kmul => exact Or.inl (hx.fst.scalar.height s.pos s.small)
    case kinv => exact hx.scalar.height s.pos s.small }

theorem doubling {c : Twin.Tree} {a : ℕ} (s t : WeightBits.State k)
    (hs : Covered s.den s.bound x) (ht : FieldAt t.den t.bound x)
    (hc : Within k c) (hx : s.bound ≤ b) (hy : t.bound ≤ b)
    (ha : (c.schedule x).eval.2 ≤ a) :
    RecordedBits (observe c x) ((b+2)*2^a) := by
  obtain ⟨u,hu,hr,ho⟩ := coverage (s:=s)
    (static_of_within (doubleWeight k) (fun _ h => h) hc) hs (hc.observed_peak x)
  obtain ⟨v,hv,hr',ho'⟩ := coverage (s:=t)
    (static_of_within (doubleField k) (fun _ h => h) hc) ht (fun _ _ => trivial)
  have bu := (Nat.le_add_right u.bound 2).trans
    ((Double.growth hu).trans (Nat.mul_le_mul (Nat.add_le_add_right hx 2)
      (Nat.pow_le_pow_right (by decide) ha)))
  have bv := (Nat.le_add_right v.bound 2).trans
    ((Double.growth hv).trans (Nat.mul_le_mul (Nat.add_le_add_right hy 2)
      (Nat.pow_le_pow_right (by decide) ha)))
  rw [RecordedBits,erase_observe]
  exact ⟨fun e he =>
    ⟨fits u v (hr e he).1 (hr' e he).1 bu bv, fits u v (hr e he).2 (hr' e he).2 bu bv⟩,
    fits u v ho ho' bu bv⟩

end WLMI.History
