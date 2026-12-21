import WLMI.Reduction.Aggregate
import WLMI.Random.Random
import WLMI.Random.Runtime

/-!
# Anti-concentration using only independent fair bits

Toggling one distinguished input bit gives an injection from bad masks
into good masks. No field-size or characteristic hypothesis is needed.
-/
noncomputable section
namespace WLMI.LV
open Finset
variable {Ω ι : Type} [Fintype Ω] {m l : ℕ}

theorem mass_mono {P Q : Ω → Prop} (h : ∀ w, P w → Q w) : mass P ≤ mass Q := by
  classical
  exact card_le_card (fun w hw => mem_filter.mpr ⟨mem_univ _,h w (mem_filter.mp hw).2⟩)

theorem union_bound (P : Ω → Prop) (E : Finset ι) (Q : ι → Ω → Prop)
    (h : ∀ w, P w → ∃ e ∈ E, Q e w) : mass P ≤ ∑ e ∈ E, mass (Q e) := by
  classical
  let S := fun e => univ.filter (Q e)
  have hs : univ.filter P ⊆ E.biUnion S := by
    intro w hw
    obtain ⟨e,he,hq⟩ := h w (mem_filter.mp hw).2
    exact mem_biUnion.mpr ⟨e,he,mem_filter.mpr ⟨mem_univ _,hq⟩⟩
  exact (card_le_card hs).trans card_biUnion_le

theorem half (P : Ω → Prop) (f : Ω → Ω) (hf : Function.Involutive f)
    (h : ∀ w, P w → ¬ P (f w)) : 2*mass P ≤ Fintype.card Ω := by
  classical
  have hc : #{w | P w} ≤ #{w | ¬P w} := by
    apply card_le_card_of_injOn f _ hf.injective.injOn
    intro w hw
    exact mem_filter.mpr ⟨mem_univ _,h w (mem_filter.mp hw).2⟩
  have he := card_filter_add_card_filter_not (s := univ) P
  rw [card_univ] at he
  rw [two_mul]
  exact (Nat.add_le_add_left hc _).trans_eq he

theorem missed (P : Ω → Prop) (hp : 2*mass P ≤ Fintype.card Ω) (l : ℕ) :
    2^l * mass (fun b : Fin l → Ω => ∀ i, P (b i)) ≤ Fintype.card (Fin l → Ω) := by
  rw [all_mass,Fintype.card_fun,Fintype.card_fin,← mul_pow]
  exact Nat.pow_le_pow_left hp l

end WLMI.LV

namespace WLMI.Reduce
open Finset LV
variable {K : Type} [Field K] {r n m : ℕ}

abbrev Mask (m : ℕ) := Fin m → Bool

def flipAt (k : Fin m) (b : Mask m) : Mask m := fun j => if j = k then !(b j) else b j

theorem flip_inv (k : Fin m) : Function.Involutive (flipAt k) := by
  intro b
  funext j; by_cases hj : j = k <;> simp [flipAt,hj]

theorem flip_ne (x : Input K r n) (e : Fin m → Fin n) (k : Fin m) (L : Form K (r*r))
    (h : L (tensor x (e k)) ≠ 0) (b : Mask m) :
    L (aggregate x e b) ≠ L (aggregate x e (flipAt k b)) := by
  unfold aggregate
  rw [← add_sum_erase _ _ (mem_univ k),← add_sum_erase _ (fun j =>
    if flipAt k b j then tensor x (e j) else 0) (mem_univ k)]
  have he : ∑ j ∈ univ.erase k, (if flipAt k b j then tensor x (e j) else 0) =
      ∑ j ∈ univ.erase k, (if b j then tensor x (e j) else 0) :=
    sum_congr rfl fun j hj => by simp [flipAt,(mem_erase.mp hj).1]
  rw [he,map_add,map_add]
  intro hn
  have hg := add_right_cancel hn
  cases hb : b k <;> simp [flipAt,hb,h,h.symm] at hg

theorem mask_zero (x : Input K r n) (e : Fin m → Fin n) (k : Fin m) (L : Form K (r*r))
    (h : L (tensor x (e k)) ≠ 0) :
    2*mass (fun b => L (aggregate x e b) = 0) ≤ Fintype.card (Mask m) :=
  half _ _ (flip_inv k) fun b hb hb' => flip_ne x e k L h b (hb.trans hb'.symm)

theorem mask_ann (x : Input K r n) (e : Fin m → Fin n) (L : Form K (r*r))
    (h : ∀ j, L (tensor x (e j)) = 0) (b : Mask m) : L (aggregate x e b) = 0 := by
  rw [aggregate,map_sum]
  apply sum_eq_zero
  intro j _
  cases b j <;> simp [h]

end WLMI.Reduce
end

/-! # Charging failures only along the deterministic reference execution -/
noncomputable section
namespace WLMI.LV
open Finset

abbrev Bits (m l : ℕ) := Fin l → Reduce.Mask m
def bits (m l : ℕ) : Source (Bits m l) := .array l (.array m .fair)

variable {m l a b d : ℕ} {P Q : Bits m l → Prop}

def Likely (P : Bits m l → Prop) (a : ℕ) : Prop :=
  2^l * mass (fun w => ¬ P w) ≤ a * Fintype.card (Bits m l)

theorem certain (h : ∀ w, P w) : Likely P a := by
  simp [Likely,mass,h]

theorem Likely.map (hp : Likely P a) (h : ∀ w, P w → Q w) : Likely Q a :=
  le_trans (Nat.mul_le_mul_left _ (mass_mono fun w => mt (h w))) hp

theorem Likely.loosen (hp : Likely P a) (h : a ≤ b) : Likely P b :=
  hp.trans (Nat.mul_le_mul_right _ h)

theorem mass_dec (P : Bits m l → Prop) [DecidablePred P] :
    mass P = #{w | P w} := by unfold mass; congr

theorem Likely.and (hp : Likely P a) (hq : Likely Q b) :
    Likely (fun w => P w ∧ Q w) (a+b) := by
  classical
  have he : mass (fun w => ¬(P w ∧ Q w)) ≤ mass (fun w => ¬P w) + mass (fun w => ¬Q w) := by
    rw [mass_dec,mass_dec,mass_dec]
    apply le_trans _ (card_union_le _ _)
    apply card_le_card
    intro w hw
    refine mem_union.mpr ?_
    by_cases h : P w
    · exact .inr (mem_filter.mpr ⟨mem_univ _,fun q => (mem_filter.mp hw).2 ⟨h,q⟩⟩)
    · exact .inl (mem_filter.mpr ⟨mem_univ _,h⟩)
  unfold Likely
  apply le_trans (Nat.mul_le_mul_left _ he)
  rw [mul_add,add_mul]
  exact Nat.add_le_add hp hq

theorem Likely.all {ι : Type} [Fintype ι] {f : ι → Bits m l → Prop}
    (h : ∀ i, Likely (f i) a) :
    Likely (fun w => ∀ i, f i w) (Fintype.card ι * a) := by
  classical
  have hu := union_bound (fun w => ¬ ∀ i, f i w) univ (fun i w => ¬ f i w)
    (by intro w hw; obtain ⟨i,hi⟩ := not_forall.mp hw; exact ⟨i,mem_univ _,hi⟩)
  unfold Likely
  apply le_trans (Nat.mul_le_mul_left _ hu)
  rw [mul_sum]
  simpa [mul_assoc] using sum_le_sum (s := univ) (fun i _ =>
    show 2^l * mass (fun w => ¬ f i w) ≤ _ from h i)

end WLMI.LV
end

/-! # Counting adaptive choices on finite uniform sample spaces -/
noncomputable section
namespace WLMI.LV
open Finset
variable {Ω Γ Ξ : Type} [Fintype Ω] [Fintype Γ] [Fintype Ξ] {a b : ℕ}

theorem mass_sum (P : Ω → Prop) [DecidablePred P] :
    mass P = ∑ w, if P w then 1 else 0 := by
  classical
  rw [← sum_filter,sum_const]
  simp only [smul_eq_mul,mul_one]
  unfold mass; congr

theorem mass_equiv (e : Ω ≃ Γ) (P : Ω → Prop) :
    mass P = mass (fun v => P (e.symm v)) := by
  classical
  rw [mass_sum,mass_sum,← e.symm.sum_comp]

theorem mass_fiber (P : Γ × Ξ → Prop) : mass P = ∑ w, mass (fun v => P (w,v)) := by
  classical
  simp_rw [mass_sum,Fintype.sum_prod_type]

theorem fiber_bound (e : Ω ≃ Γ × Ξ) (P : Ω → Prop)
    (h : ∀ w, a*mass (fun v => P (e.symm (w,v))) ≤ b*Fintype.card Ξ) :
    a*mass P ≤ b*Fintype.card Ω := by
  rw [mass_equiv e,mass_fiber,mul_sum,Fintype.card_congr e,Fintype.card_prod]
  apply (sum_le_sum (s := univ) fun i _ => h i).trans
  rw [sum_const,card_univ,smul_eq_mul,mul_left_comm]

theorem all_size (P : Ω → Prop) (Γ : Type) [Fintype Γ] [DecidableEq Γ] :
    mass (fun w : Γ → Ω => ∀ i, P (w i)) = mass P ^ Fintype.card Γ := by
  classical
  let e : {w : Γ → Ω // ∀ i, P (w i)} ≃ (Γ → {w // P w}) :=
    ⟨fun w i => ⟨w.val i,w.property i⟩, fun w => ⟨fun i => (w i).val,fun i => (w i).property⟩,
      fun _ => rfl, fun _ => rfl⟩
  unfold mass
  rw [← Fintype.card_subtype, ← Fintype.card_subtype, Fintype.card_congr e,Fintype.card_fun]

theorem mass_compl (P : Ω → Prop) :
    mass P + mass (fun x => ¬P x) = Fintype.card Ω := by
  classical
  rw [mass_sum,mass_sum,← sum_add_distrib]
  convert sum_const (s := univ (α := Ω)) (b := (1:ℕ)) using 1
  · apply sum_congr rfl; intro i _; by_cases hi : P i <;> simp [hi]
  · simp

theorem mass_disj (P Q : Ω → Prop) :
    mass (fun v => P v ∨ Q v) ≤ mass P + mass Q := by
  classical
  rw [mass_sum,mass_sum,mass_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  by_cases h : P i <;> by_cases h' : Q i <;> simp [h,h']

theorem mass_union_all (P : Ω → Prop) (Q : Γ → Ω → Prop)
    (h : ∀ w, P w → ∃ i, Q i w) (hs : ∀ i, a*mass (Q i) ≤ b) :
    a*mass P ≤ Fintype.card Γ*b := by
  apply le_trans (Nat.mul_le_mul_left _ (union_bound P univ Q (by simpa using h)))
  rw [mul_sum]
  simpa using sum_le_sum (s := univ) (fun i _ => hs i)

end WLMI.LV
end

/-! # Composition of cost and error bounds with one shared random tape -/
noncomputable section
namespace WLMI.LV
open Model
variable {K X Y Z : Type} [Field K] [DecidableEq K] {N l t u e d : ℕ}

abbrev Trial (K : Type) [Field K] [DecidableEq K] (N l : ℕ) (X Y : Type) :=
  Cmd K (X × Bits N l) Y

def Follows (p : Trial K N l X Y) (x : X) (y : Y) (t e : ℕ) : Prop :=
  Likely (fun b => (p.run (x,b)).1 = y ∧ (p.run (x,b)).2 ≤ t) e

def chain (p : Trial K N l X Y) (q : Trial K N l Y Z) : Trial K N l X Z :=
  .seq (.pair p (.atom .snd)) q

def pureCmd (p : Cmd K X Y) : Trial K N l X Y := .seq (.atom .fst) p

variable {x : X} {y : Y} {z : Z} {p : Trial K N l X Y}
  {q : Trial K N l Y Z} {s : Trial K N l X Z}

theorem Follows.loosen (h : Follows p x y t e) (ht : t ≤ u) (he : e ≤ d) :
    Follows p x y u d :=
  (Likely.loosen h he).map (fun _ a => ⟨a.1,a.2.trans ht⟩)

theorem Follows.chain (h : Follows p x y t e) (g : Follows q y z u d) :
    Follows (LV.chain p q) x z (t+2+u) (e+d) := by
  apply (Likely.and h g).map
  rintro b ⟨⟨ha,hb⟩,⟨hc,hd⟩⟩
  simp only [LV.chain,Cmd.run,Atom.ticks,addCost,ha,hc]
  exact ⟨trivial,by omega⟩

theorem pure_follows {f : X → Y} (b : Build K f t) (x : X) :
    Follows (pureCmd (N := N) (l := l) b.program) x (f x) (1+t) 0 := by
  apply certain
  intro w; simp only [pureCmd,Cmd.run,Atom.ticks,addCost]
  exact ⟨(b.spec _).1,Nat.add_le_add_left (b.spec _).2 _⟩

end WLMI.LV
end

/-! # Combining independent guarded runs with a shared random input -/
noncomputable section
namespace WLMI.LV
open Finset Model
variable {K X Y Z U Ω Γ : Type} [Field K] [DecidableEq K]
  {a b t u m l : ℕ} {x : X} {P : Y → Prop} {Q : Z → Prop} {R : U → Prop}

variable {p : Program K X (Option Y) Ω} {q : Program K X (Option Z) Γ}

theorem success_iff [Fintype Ω] :
    Success p x m ↔ Fintype.card Ω ≤ m * mass (fun w => (p.run x w).1 ≠ none) := by
  unfold Success
  have he := mass_compl (fun w => (p.run x w).1 = none)
  have hm := congrArg (m * ·) he
  rw [mul_add] at hm
  dsimp only [Ne] at *
  omega

theorem mass_both [Fintype Ω] [Fintype Γ] (P : Ω → Prop) (Q : Γ → Prop) :
    mass (fun z : Ω × Γ => P z.1 ∧ Q z.2) = mass P * mass Q := by
  classical
  rw [mass_fiber,mass_sum P,sum_mul]
  apply sum_congr rfl
  intro w _
  by_cases hw : P w <;> simp [hw,mass]

def pre {f : U → X} (A : Build K f a) (p : Program K X (Option Y) Ω) :
    Program K U (Option Y) Ω :=
  ⟨p.coins,.seq (.pair (.seq (.atom .fst) A.program) (.atom .snd)) p.code⟩

variable {f : U → X} (A : Build K f a) {z : U}

theorem pre_eq (p : Program K X (Option Y) Ω) (w : Ω) (z : U) :
    ((pre A p).run z w).1 = (p.run (f z) w).1 := by
  simp only [Program.run,pre,Cmd.run,addCost,(A.spec _).1]

theorem pre_safe (h : Safe p (f z) P) : Safe (pre A p) z P := by
  intro w y hy; rw [pre_eq] at hy; exact h w y hy

theorem pre_fast (h : Fast p (f z) t) : Fast (pre A p) z (a+4+t) := by
  intro w
  have ht := h w
  have ha := (A.spec z).2
  simp only [Program.run,pre,Cmd.run,Atom.ticks,addCost,(A.spec _).1] at ht ⊢
  omega

theorem pre_success [Fintype Ω] (h : Success p (f z) m) :
    Success (pre A p) z m := by
  simpa only [Success,pre_eq] using h

def combineO (g : Y × Z → U) (v : Option Y × Option Z) : Option U :=
  v.1.bind fun y => v.2.map fun z => g (y,z)

theorem combineO_some {g : Y × Z → U} {v : Option Y × Option Z} {w : U} :
    combineO g v = some w ↔ ∃ y z, v.1 = some y ∧ v.2 = some z ∧ g (y,z) = w := by
  simp [combineO,Option.bind_eq_some_iff,Option.map_eq_some_iff]

def combineCode {g : Y × Z → U} (B : Build K g b) : Build K (combineO g) (b+40) := by
  open Model.Build in
    apply Build.limit
    · refine' (casesO (K := K) (p := fun z : Option Y × Option Z => z.1)
        (f := fun _ => none) (g := fun x y => x.2.map (fun z => g (y,z)))
        (atom .fst) (atom .nil) _).equal _
      rotate_left
      · exact mapO (atom .fst).proj₂
          ((pair (atom .fst).proj₂ (atom .snd)).seq B)
      · intro z; unfold combineO; cases z.1 <;> rfl
    · omega

variable {g : Y × Z → U} (B : Build K g b)

def duo (p : Program K X (Option Y) Ω) (q : Program K X (Option Z) Γ) :
    Program K X (Option U) (Ω × Γ) :=
  ⟨.pair p.coins q.coins,
    .seq (.pair
      (.seq (.pair (.atom .fst) (.seq (.atom .snd) (.atom .fst))) p.code)
      (.seq (.pair (.atom .fst) (.seq (.atom .snd) (.atom .snd))) q.code))
      (combineCode B).program⟩

theorem duo_eq (p : Program K X (Option Y) Ω) (q : Program K X (Option Z) Γ)
    (x : X) (w : Ω × Γ) :
    ((duo B p q).run x w).1 = combineO g ((p.run x w.1).1,(q.run x w.2).1) := by
  simp only [Program.run,duo,Cmd.run,addCost,((combineCode B).spec _).1]

theorem duo_safe (h : Safe p x P) (j : Safe q x Q)
    (he : ∀ y z, P y → Q z → R (g (y,z))) : Safe (duo B p q) x R := by
  intro w v hv
  rw [duo_eq,combineO_some] at hv
  obtain ⟨y,z,hy,hz,rfl⟩ := hv
  exact he y z (h w.1 _ hy) (j w.2 _ hz)

theorem duo_fast (h : Fast p x t) (j : Fast q x u) : Fast (duo B p q) x (t+u+b+50) := by
  intro w
  have ht := h w.1
  have hu := j w.2
  have hb := ((combineCode B).spec ((p.run x w.1).1,(q.run x w.2).1)).2
  simp only [Program.run,duo,Cmd.run,Atom.ticks,addCost,Source.cost] at ht hu hb ⊢
  omega

theorem duo_success [Fintype Ω] [Fintype Γ] (h : Success p x m) (j : Success q x l) :
    Success (duo B p q) x (m*l) := by
  rw [success_iff,Fintype.card_prod]
  apply (Nat.mul_le_mul (success_iff.mp h) (success_iff.mp j)).trans
  rw [mul_mul_mul_comm,← mass_both]
  apply Nat.mul_le_mul_left
  apply mass_mono
  rintro w ⟨ha,hb⟩
  rw [duo_eq]
  cases hu : (p.run x w.1).1 <;> cases hv : (q.run x w.2).1 <;>
    simp_all only [ne_eq,combineO,Option.bind_some,Option.map_some,reduceCtorEq,not_true_eq_false,
      not_false_eq_true]

end WLMI.LV
end

/-! # Counting bad coordinates of a random specialization -/
noncomputable section
namespace WLMI.LV
open Finset Function
variable {Ω Γ S : Type} [Fintype Ω] [Fintype Γ] [Fintype S]
  {P Q : Ω → Prop} {a b c d : ℕ}

def Usually (d : ℕ) (P : Ω → Prop) (a : ℕ) :=
  d * mass (fun z => ¬ P z) ≤ a * Fintype.card Ω

theorem always (h : ∀ z, P z) : Usually d P a := by
  simp [Usually,mass,h]

theorem Usually.map (h : Usually d P a) (h' : ∀ z, P z → Q z) :
    Usually d Q a :=
  le_trans (Nat.mul_le_mul_left _ (mass_mono (fun z => mt (h' z)))) h

theorem Usually.loosen (h : Usually d P a) (hb : a ≤ b) :
    Usually d P b := h.trans (Nat.mul_le_mul_right _ hb)

theorem Usually.and (hp : Usually d P a) (hq : Usually d Q b) :
    Usually d (fun z => P z ∧ Q z) (a+b) := by
  have h := mass_mono (P:=fun z => ¬ (P z ∧ Q z)) (Q:=fun z => ¬ P z ∨ ¬ Q z)
    (fun _ h => not_and_or.mp h)
  apply le_trans (Nat.mul_le_mul_left d (h.trans (mass_disj _ _)))
  rw [mul_add,add_mul]
  exact Nat.add_le_add hp hq

theorem Usually.all {f : Γ → Ω → Prop} (h : ∀ i, Usually d (f i) a) :
    Usually d (fun z => ∀ i, f i z) (Fintype.card Γ*a) := by
  unfold Usually
  rw [mul_assoc]
  exact mass_union_all _ (fun i z => ¬ f i z) (fun _ h' => not_forall.mp h') h

theorem Usually.exists [Nonempty Ω] (h : Usually d P a) (ha : a < d) :
    ∃ z, P z := by
  by_contra! hn
  have he := mass_compl P
  have hz : mass P = 0 := by simp [mass,hn]
  rw [hz,zero_add] at he
  rw [Usually,he] at h
  exact (Nat.mul_lt_mul_of_pos_right ha Fintype.card_pos).not_ge h

theorem Usually.pull (e : Γ ≃ Ω) (h : Usually d P a) :
    Usually d (fun x => P (e x)) a := by
  unfold Usually
  rw [mass_equiv e,Fintype.card_congr e]
  simpa [Usually] using h

theorem Usually.fiber {P : Γ × Ω → Prop} {Q : Γ → Prop} (h : Usually d Q a)
    (h' : ∀ u, Q u → Usually d (fun v => P (u,v)) b) :
    Usually d P (a+b) := by
  have h₁ : Usually d (fun z : Γ × Ω => Q z.1) a := by
    rw [Usually,mass_equiv (Equiv.prodComm _ _),mass_fiber]
    change d * (∑ _ : Ω, mass (fun v => ¬Q v)) ≤ _
    rw [sum_const,card_univ,smul_eq_mul,Fintype.card_prod,
      mul_left_comm d, mul_comm (Fintype.card Γ), mul_left_comm a]
    exact Nat.mul_le_mul_left _ h
  have h₂ : Usually d (fun z => Q z.1 → P z) b := by
    apply fiber_bound (Equiv.refl _)
    intro u
    change d * mass (fun v => ¬ (Q u → P (u,v))) ≤ b * Fintype.card Ω
    by_cases hq : Q u
    · simpa only [hq,true_implies,Usually] using h' u hq
    · simp [hq,mass]
  exact (h₁.and h₂).map fun _ hx => hx.2 hx.1

theorem Usually.one [DecidableEq Γ] (j : Γ) {P : (Γ → S) → Prop}
    (h : ∀ x y, (∀ i, i ≠ j → x i = y i) → ¬ P x → ¬ P y → x j = y j) :
    Usually (Fintype.card S) P 1 := by
  classical
  let e := (Equiv.funSplitAt j S).trans (Equiv.prodComm _ _)
  apply fiber_bound e
  intro u
  rw [one_mul]
  apply le_trans _ (Nat.mul_one (Fintype.card S)).le
  apply Nat.mul_le_mul_left
  rw [show mass (fun v => ¬ P (e.symm (u,v))) = #{v | ¬ P (e.symm (u,v))} by unfold mass; congr]
  apply card_le_one.mpr
  intro a ha b hb
  let x := e.symm (u,a)
  let y := e.symm (u,b)
  have hx : e x = (u,a) := e.apply_symm_apply _
  have hy : e y = (u,b) := e.apply_symm_apply _
  have ho : ∀ i, i ≠ j → x i = y i := fun i hi =>
    congrFun (congrArg Prod.fst (hx.trans (show (u,a) = (u,a) from rfl)) :
      (fun k : {i // i ≠ j} => x k.val) = u) ⟨i,hi⟩ |>.trans
      (congrFun (congrArg Prod.fst hy :
      (fun k : {i // i ≠ j} => y k.val) = u) ⟨i,hi⟩).symm
  exact (show x j = a from congrArg Prod.snd hx).symm.trans
    ((h x y ho (mem_filter.mp ha).2 (mem_filter.mp hb).2).trans (congrArg Prod.snd hy))

end WLMI.LV
end

/-! # A random prefix reused in two independent attempts -/
noncomputable section
namespace WLMI.LV
open Finset Model
variable {K X Y Z U Ω Γ : Type} [Field K] [DecidableEq K]
  {a b t u m l : ℕ} {x : X} {P : Y → Prop} {Q : Z → Prop} {R : U → Prop}

variable {p : Program K (X × Γ) (Option Y) Ω} (s : Source Γ)

def shared (p : Program K (X × Γ) (Option Y) Ω) :
    Program K X (Option Y) (Γ × Ω) :=
  ⟨.pair s p.coins,
    .seq (.pair (.pair (.atom .fst) (.seq (.atom .snd) (.atom .fst)))
      (.seq (.atom .snd) (.atom .snd))) p.code⟩

theorem shared_eq (p : Program K (X × Γ) (Option Y) Ω) (x : X) (w : Γ × Ω) :
    ((shared s p).run x w).1 = (p.run (x,w.1) w.2).1 := by simp only [shared,Program.run,Cmd.run,addCost]

theorem shared_safe (h : ∀ v, Safe p (x,v) P) : Safe (shared s p) x P :=
  by intro w y hy; rw [shared_eq] at hy; exact h w.1 w.2 _ hy

theorem shared_fast (h : ∀ v, Fast p (x,v) t) : Fast (shared s p) x (s.cost+t+8) := by
  intro w
  have hh := h w.1 w.2
  simp only [shared,Program.run,Cmd.run,Atom.ticks,Source.cost,addCost] at hh ⊢
  omega

theorem shared_success [Fintype Ω] [Fintype Γ] {H : Γ → Prop}
    (hs : Fintype.card Γ ≤ a * mass H) (h : ∀ v, H v → Success p (x,v) m) :
    Success (shared s p) x (a*m) := by
  classical
  rw [success_iff,Fintype.card_prod,mass_fiber]
  apply (Nat.mul_le_mul_right _ hs).trans
  rw [mul_assoc,mul_assoc,mass_sum H,sum_mul]
  apply Nat.mul_le_mul_left
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  by_cases hi : H i
  · rw [ite_eq_left hi,one_mul]
    simp only [shared_eq]
    exact success_iff.mp (h i hi)
  · simp [hi]

end WLMI.LV
end
