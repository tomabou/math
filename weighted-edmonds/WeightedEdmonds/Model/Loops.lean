import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.SplitIfs
import WeightedEdmonds.Model.Programs

noncomputable section
namespace Cost

open scoped Classical

namespace Scan

def seek (n : ℕ) (p : Fin n → Prop) : ℕ → ℕ
  | 0 => n
  | j+1 => if seek n p j = n then
      (if h : j < n then if p ⟨j,h⟩ then j else n else n) else seek n p j

variable {n i : ℕ} {p : Fin n → Prop}

theorem bound (n : ℕ) (p : Fin n → Prop) (i : ℕ) : seek n p i ≤ n := by
  induction i with
  | zero => exact le_rfl
  | succ i hi => rw [seek]; split_ifs <;> omega

theorem ok (h : seek n p i < n) : p ⟨_,h⟩ := by
  induction i with
  | zero => exact False.elim ((Nat.lt_irrefl _) h)
  | succ i ih =>
    suffices aux : ∃ j : Fin n, j.val = seek n p (i+1) ∧ p j by
      obtain ⟨j,hj,hp⟩ := aux
      exact (show j = ⟨_,h⟩ from Fin.ext hj) ▸ hp
    rw [seek] at h ⊢
    split_ifs at * with h₁ h₂ h₃
    all_goals first | exact ⟨_,rfl,h₃⟩ | exact ⟨_,rfl,ih h⟩ | omega

theorem hit (j : Fin n) (hp : p j) (hj : j.val < i) : seek n p i ≤ j.val := by
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases h : j.val < i
    · have lt := ih h
      rw [seek,if_neg (by omega)]
      exact lt
    · have eq : i = j.val := by omega
      subst i
      rw [seek,dif_pos j.isLt,if_pos hp]
      split
      · exact le_rfl
      · suffices z : ∀ m : ℕ, seek n p m = n ∨ seek n p m < m by
          rcases z j.val with hl|hl <;> omega
        intro m
        induction m with
        | zero => exact Or.inl rfl
        | succ m hm => rw [seek]; split_ifs <;> omega

end Scan

def first (n : ℕ) (p : Fin n → Prop) : ℕ := Scan.seek n p n

variable {n : ℕ} {p : Fin n → Prop}

theorem first_le (n : ℕ) (p : Fin n → Prop) : first n p ≤ n := Scan.bound ..
theorem first_ok (h : first n p < n) : p ⟨_,h⟩ := Scan.ok h
theorem first_min (j : Fin n) (h : p j) : first n p ≤ j.val := Scan.hit j h j.isLt
theorem first_lt_iff : first n p < n ↔ ∃ j, p j :=
  ⟨fun h => ⟨_,first_ok h⟩,by
    rintro ⟨j,h⟩
    exact (first_min j h).trans_lt j.isLt⟩

end Cost

end

noncomputable section
namespace Cost

/-- Fixed width tuples are numbered using ordinary mixed radix indexing. -/
def radix (m : ℕ) : (t : ℕ) → (Fin t → Fin m) ≃ Fin (m^t)
  | 0 => Fintype.equivFinOfCardEq (by simp)
  | t+1 => (Fin.consEquiv (fun _ => Fin m)).symm.trans
    (((Equiv.refl _).prodCongr (radix m t)).trans
      (finProdFinEquiv.trans (finCongr (pow_succ' m t).symm)))

end Cost

end

noncomputable section
namespace UCost
open Cost (Val Prog Result Op nb ib)

variable {S : Spec} {X Y Z : Type} {χ : X → S.I} {E : Env S χ}
  {σ : Y → X} {D : Env S (χ ∘ σ)} {τ : Z → Y} {U : Env S (χ ∘ σ ∘ τ)}

variable {n : X → ℕ}

/-- Uniform realization of a possibly relational specification. -/
def HasRun (E : Env S χ) (r : (x : X) → Val (S.K (χ x)) → Prop) : Prop :=
  ∃ f : (x : X) → Val (S.K (χ x)), P E f ∧ ∀ x, r x (f x)

theorem HasRun.mono {r t : (x : X) → Val (S.K (χ x)) → Prop} (h : HasRun E r)
    (imp : ∀ x v, r x v → t x v) : HasRun E t := by
  obtain ⟨f,hf,h⟩ := h
  exact ⟨_,hf,fun _ => imp _ _ (h _)⟩

namespace Loop
variable (n) (r : (x : X) → ℕ → Val (S.K (χ x)) → Prop)
structure Input where
  x : X
  i : ℕ
  lt : i < n x
  v : Val (S.K (χ x))
  good : r x i v

abbrev Fits (E : Env S χ) (n : X → ℕ) (r : (x : X) → ℕ → Val (S.K (χ x)) → Prop) :=
  ∃ b, Bits E b ∧ ∀ x i, i ≤ n x → ∀ v, r x i v → v.height (S.H (χ x)) ≤ b x

variable {n r} (hn : Small E n) (bound : Fits E n r)

def env (hn : Small E n) (bound : Fits E n r) : Env S (χ ∘ Input.x (n := n) (r := r)) := by
  let A := E.pull (Input.x (n := n) (r := r))
  refine A.bind (fun y => .pair (.nat y.i) y.v) ?_
  obtain ⟨b,hb,vb⟩ := bound
  simp only [Val.height]
  apply Bits.max
  · exact (hn.nb.bits.comp (E.to_pull _)).mono fun y => nb_mono y.lt.le
  · exact (hb.comp (E.to_pull _)).mono fun y => vb y.x y.i y.lt.le y.v y.good

theorem fromEnv : From E Input.x (env hn bound) := by
  unfold env; exact (E.to_pull _).trans (Env.to_bind ..)

theorem index : N (env hn bound) Input.i :=
  ⟨(P.input (env hn bound)).snd.fst,
    (hn.comp (fromEnv hn bound)).mono fun y => y.lt.le⟩

theorem state : P (env hn bound) Input.v :=
  (P.input (env hn bound)).snd.snd

end Loop

/-- The body is proved once on the entire family of legal states. The
same piece of syntax is reused for every iteration, size and instance.
Only the height of the live state has to be bounded by the invariant.
The bounds for the body's temporary values and total work follow. -/
theorem P.iterate (hn : N E n) (r : (x : X) → ℕ → Val (S.K (χ x)) → Prop)
    (h0 : HasRun E (fun x => r x 0))
    (bound : Loop.Fits E n r)
    (step : ∀ {Y : Type} {σ : Y → X} {D : Env S (χ ∘ σ)}, From E σ D →
      ∀ i : Y → ℕ, N D i → (∀ y, i y < n (σ y)) →
      ∀ v : (y : Y) → Val (S.K (χ (σ y))), P D v → (∀ y, r (σ y) (i y) (v y)) →
        HasRun D (fun y => r (σ y) (i y + 1))) :
    HasRun E (fun x => r x (n x)) := by
  obtain ⟨q,hq,tq,bq⟩ := hn.code
  obtain ⟨a,⟨p,hp,tp,bp⟩,ha⟩ := h0
  obtain ⟨v,⟨b,hb,⟨d,td⟩,⟨e,be⟩⟩,hv⟩ := step (Loop.fromEnv hn.small bound)
    _ (Loop.index hn.small bound) Loop.Input.lt _ (Loop.state hn.small bound) Loop.Input.good
  let t (x : X) := (E.size x + 2)^d
  let w (x : X) := (E.bits x + 2)^e
  let Q x := q.run (S.H (χ x)) (E.data x)
  let A x := p.run (S.H (χ x)) (E.data x)
  let C x := Prog.count (Q x) (A x) (b.run (S.H (χ x))) (E.data x)
  have inv (x : X) (i : ℕ) (h : i ≤ n x) :
      r x i (C x i).out ∧
      (C x i).time ≤ (Q x).time + (A x).time + 4 + i*(t x + 8) ∧
      (C x i).peak ≤ max (max (Q x).peak (max (nb (Q x).out.asN) (A x).peak)) (w x) := by
    induction i with
    | zero =>
      refine ⟨?_,by simp [C,Prog.count],le_max_left ..⟩
      change r _ _ (p.run (S.H (χ x)) (E.data x)).out
      rw [hp]; exact ha _
    | succ i ih =>
      obtain ⟨valid,time,peak⟩ := ih (Nat.le_of_succ_le h)
      let y : Loop.Input n r := ⟨x,i,h,(C x i).out,valid⟩
      have ok := hv y
      rw [←hb] at ok
      refine ⟨ok,?_,max_le peak (le_trans (be y) (le_max_right ..))⟩
      rw [Nat.succ_mul,←Nat.add_assoc]
      apply le_trans _ (Nat.add_le_add time (Nat.add_le_add_right (td y) 8))
      change (C x i).time + _ + _ ≤ _
      exact (Nat.add_assoc ..).le
  let z := Prog.loop q p b
  have finish (x : X) : z.run (S.H (χ x)) (E.data x) = C x (n x) := by
    have h : (Q x).out.asN = n x := by simp only [Q,hq,Val.asN]
    change C x (Q x).out.asN = _
    rw [h]
  refine ⟨fun x => (C x (n x)).out,⟨z,fun x => congrArg Result.out (finish x),?_,?_⟩,
    fun x => (inv x _ le_rfl).1⟩
  · simp only [finish]
    have st : Small E t := ⟨d,fun _ => le_rfl⟩
    exact (((tq.add tp).add (.const 4)).add (hn.small.mul (st.add (.const 8)))).mono
      fun x => (inv x _ le_rfl).2.1
  · simp only [finish]
    have bw : Bits E w := ⟨e,fun _ => le_rfl⟩
    have bc : Bits E (fun x => nb (Q x).out.asN) := by
      simp only [Q,hq,Val.asN]; exact hn.small.nb.bits
    exact ((bq.max (bc.max bp)).max bw).mono fun x => (inv x _ le_rfl).2.2

theorem P.loop (hn : N E n) {a : (x : X) → ℕ → Val (S.K (χ x))}
    (h0 : P E (fun x => a x 0))
    (step : ∀ {Y : Type} {σ : Y → X} {D : Env S (χ ∘ σ)}, From E σ D →
      ∀ i : Y → ℕ, N D i → (∀ y, i y < n (σ y)) →
        P D (fun y => a (σ y) (i y)) → P D (fun y => a (σ y) (i y + 1)))
    (bound : ∃ b, Bits E b ∧ ∀ x i, i ≤ n x → (a x i).height (S.H (χ x)) ≤ b x) :
    P E (fun x => a x (n x)) := by
  have aux : HasRun E (fun x v => v = a x (n x)) := by
    apply P.iterate hn (fun x i v => v = a x i) ⟨_,h0,fun _ => rfl⟩
    · obtain ⟨b,hb,h⟩ := bound
      exact ⟨_,hb,fun x i hi v hv => hv.symm ▸ h x i hi⟩
    · intro _ _ _ e i hi lt v hv h
      exact ⟨_,step e i hi lt (hv.congr h),fun _ => rfl⟩
  obtain ⟨_,hp,h⟩ := aux
  exact hp.congr h

/-- One step of division by bounded search. The scan first accepts
all multiples of the positive divisor which fit in the dividend,
then retains the largest successful multiplier. -/
theorem divScanStep (a b i : ℕ) :
    Min.min (i+1) (a/b) =
      if b = 0 then 0 else if (i+1)*b ≤ a then i+1 else Min.min i (a/b) := by
  by_cases hb : b = 0
  · simp [hb]
  rw [if_neg hb]
  have he : i+1 ≤ a/b ↔ (i+1)*b ≤ a := Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hb)
  split <;> omega

theorem N.div {f g : X → ℕ} (hf : N E f) (hg : N E g) :
    N E (fun x => f x / g x) := by
  have hc : P E (fun x => .nat (Min.min (f x) (f x / g x))) := by
    apply P.loop hf (a := fun x i => .nat (Min.min i (f x / g x)))
    · simpa using (N.const (E := E) 0).code
    · intro Y σ D h i hi _ hv
      have hs : N D (fun y => Min.min (i y) (f (σ y) / g (σ y))) :=
        ⟨hv,hi.small.mono (fun _ => min_le_left ..)⟩
      have hn := hi.add (.const 1)
      have he := (hn.mul (hg.comp h)).le (hf.comp h)
      exact (N.branch ((hg.comp h).eq (.const 0)) (.const 0)
        (N.branch he hn hs)).code.congr (fun y => congrArg Val.nat (divScanStep ..).symm)
    · exact ⟨_,hf.small.nb.bits,fun _ _ hi => nb_mono ((min_le_left _ _).trans hi)⟩
  exact ⟨hc.congr (fun _ => congrArg Val.nat (min_eq_right (Nat.div_le_self ..))),
    hf.small.mono (fun _ => Nat.div_le_self ..)⟩

theorem N.mod {f g : X → ℕ} (hf : N E f) (hg : N E g) :
    N E (fun x => f x % g x) :=
  (hf.sub (hg.mul (hf.div hg))).congr fun x => by
    have := Nat.mod_add_div (f x) (g x)
    omega

end UCost

end
