import WLMI.BodyHeight.Args

/-!
# Classifying operands by the arithmetic that produced them

No height of a computed value is tested by the classification. Starting
from scalar inputs and loop indices, scan the observed events in order.
In one pass permit all additive uses, and permit multiplication by values
already available at the preceding level. Only the inverse operand needs
to be at that preceding level. An event may be ignored, so calculations
on unrelated data do not affect the certificate.
-/
noncomputable section
namespace WLMI.BodyHeight
open History Twin WeightBits

variable {b c k u n r d : ℕ} {w : Fin n → ℚ} {x y : V} {l : List Event}

inductive Seed (w : Fin n → ℚ) (u : ℕ) : V → Prop
  | weight (i : Fin n) : Seed w u (.real (w i))
  | zero : Seed w u (.real 0)
  | one : Seed w u (.real 1)
  | nat (m : ℕ) (h : m ≤ max 1 u) : Seed w u (.nat m)

/-- The field case can be treated separately. All other guards are
membership tests in the preceding level, without size comparisons. -/
def Controlled (S : V → Prop) : Event → Prop
  | (.rtimes,x) => S (.real x.fst.weight) ∨ S (.real x.snd.weight)
  | (.rinv,x) => S (.real x.weight)
  | (.nmul,x) => S (.nat x.fst.natural) ∨ S (.nat x.snd.natural)
  | _ => True

/-- The argument list is in reverse execution order. -/
def pass (base prev : V → Prop) : List Event → V → Prop
  | [],v => base v
  | e::es,v => pass base prev es v ∨
    (Args (pass base prev es) e.2 ∧ Controlled prev e ∧ Inside v (e.1.apply e.2))

def Level (w : Fin n → ℚ) (u : ℕ) (events : List Event) : ℕ → V → Prop
  | 0 => Seed w u
  | d+1 => pass (Level w u events d) (Level w u events d) events.reverse

theorem seed_good (hu : u ≤ 2^k) (h : Seed w u x) :
    (policy k).Good (WeightBits.initial k w) x := by
  let s := WeightBits.initial k w
  change Covered s.den s.bound x
  cases h with
  | zero => exact .real (RealAt.zero ..)
  | one => exact .real (RealAt.one s.small)
  | nat _ h =>
    exact .nat (h.trans (max_le (Nat.two_pow_pos _) hu) |>.trans
      (Nat.pow_le_pow_right (by decide) s.base))
  | weight i =>
    exact .real ⟨w i,rfl,((input_common w).choose_spec.2.2 _ (List.mem_ofFn.mpr
      ⟨i,rfl⟩)).mono (Nat.le_add_left ..)⟩

theorem controlled_guard {S : V → Prop}
    (hs : ∀ v, S v → Scalars k v) {e : Event} (he : Controlled S e) :
    Guard k e.1 e.2 := by
  obtain ⟨a,x⟩ := e
  cases a <;> simp only [Guard,Controlled] at he ⊢ <;> try exact trivial
  case rtimes => exact he.imp (fun h => (hs _ h).weight .here) (fun h => (hs _ h).weight .here)
  case rinv => exact (hs _ he).weight .here
  case nmul => exact he.imp (fun h => (hs _ h).natural .here) (fun h => (hs _ h).natural .here)

/-- A single terminal denominator covers every value reached on a pass. -/
theorem pass_good {S : V → Prop} (start : WeightBits.State k)
    (h0 : ∀ v, S v → (policy k).Good start v)
    (hs : ∀ v, S v → Scalars k v) (he : ∀ e ∈ l, opPeak e.1 ≤ 2^k) :
    ∃ t : WeightBits.State k, Ext start l.length t ∧
      ∀ v, pass S S l v → (policy k).Good t v := by
  induction l with
  | nil => exact ⟨_,Ext.refl _,h0⟩
  | cons e es ih =>
    obtain ⟨t,ht,hg⟩ := ih (fun a ha => he a (List.mem_cons_of_mem _ ha))
    by_cases h : Args (pass S S es) e.2 ∧ Controlled S e
    · have safe : Safe k e.1 e.2 :=
        ⟨atom_static (a:=e.1) (he e (List.mem_cons_self ..)),controlled_guard hs h.2⟩
      obtain ⟨s,hext,ho⟩ := (policy k).step (args_good hg h.1) safe
      refine ⟨s,ht.trans hext,?_⟩
      intro v hv
      rw [pass] at hv
      rcases hv with h|⟨_,_,hh⟩
      · exact (policy k).mono hext (hg _ h)
      · exact Covered.inside ho hh
    · refine ⟨t,ht.more (Nat.le_succ _),?_⟩
      intro v hv
      rw [pass] at hv
      rcases hv with hv|⟨ha,hb,_⟩
      · exact hg _ hv
      · exact False.elim (h ⟨ha,hb⟩)

def radius (w : Fin n → ℚ) (b t : ℕ) := weightBits w + 3*t + b + 4

theorem product_step {t : ℕ} (hk : 1 ≤ k) :
    k + weightBits w + t*(k+2) ≤ k * radius w b t := by
  have h₁ := Nat.mul_le_mul_right (weightBits w) hk
  have h₂ := Nat.mul_le_mul_right t hk
  unfold radius
  simp only [Nat.one_mul] at h₁ h₂
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_add,Nat.mul_add,Nat.mul_comm t k,
    ← Nat.mul_assoc,Nat.mul_right_comm k 3 t]
  omega

def CommonAt (S : V → Prop) (b : ℕ) : Prop :=
  ∃ D : ℕ, 0 < D ∧ D ≤ 2^b ∧ ∀ v, S v → Covered D b v

/-- Each level has one common denominator, even across discarded values. -/
theorem level_common (hu : u ≤ 2^b) (he : ∀ e ∈ l, opPeak e.1 ≤ 2^b)
    (w : Fin n → ℚ) (d : ℕ) :
    CommonAt (Level w u l d) ((radius w b l.length)^(d+1)) := by
  induction d with
  | zero =>
    let s := WeightBits.initial b w
    have hb : s.bound ≤ (radius w b l.length)^(0+1) := by
      rw [pow_one,initial_bound]; unfold radius; omega
    exact ⟨s.den,s.pos,s.small.trans (Nat.pow_le_pow_right (by decide) hb),
      fun _ h => Covered.mono (seed_good hu h) hb⟩
  | succ d ih =>
    let k := (radius w b l.length)^(d+1)
    have hp : 1 ≤ radius w b l.length := by unfold radius; omega
    have hk : 1 ≤ k := Nat.one_le_pow _ _ hp
    have hbk : b ≤ k := (show b ≤ radius w b l.length by unfold radius; omega).trans
      (Nat.le_self_pow (Nat.succ_ne_zero _) _)
    have ht := Nat.pow_le_pow_right (n:=2) (by decide) hbk
    obtain ⟨D,hD,hm,hr⟩ := ih
    let start : WeightBits.State k := ⟨D,k,hD,hm,le_rfl⟩
    obtain ⟨s,hg,hv⟩ := pass_good (l:=l.reverse) (S:=Level w u l d) start hr
      (fun v h => (hr v h).scalars hD hm) (fun a ha => (he a (List.mem_reverse.mp ha)).trans ht)
    have hb : s.bound ≤ (radius w b l.length)^(d+1+1) := by
      rw [pow_succ _ (d+1)]
      have g := hg.growth
      rw [List.length_reverse] at g
      exact g.trans ((Nat.add_le_add_right (Nat.le_add_right k (weightBits w)) _).trans
        (product_step hk))
    exact ⟨s.den,s.pos,s.small.trans (Nat.pow_le_pow_right (by decide) hb),
      fun _ h => Covered.mono (hv _ h) hb⟩

theorem level_size (hu : u ≤ 2^b) (he : ∀ e ∈ l, opPeak e.1 ≤ 2^b)
    (h : Level w u l d x) : Scalars ((radius w b l.length)^(d+1)) x := by
  obtain ⟨_,hd,hb,hr⟩ := level_common hu he w d
  exact (hr _ h).scalars hd hb

end WLMI.BodyHeight
