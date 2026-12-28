import WeightedEdmonds.Algorithm.State
import WeightedEdmonds.Model.PolynomialRing
import WeightedEdmonds.Tables.Storage

/-
Uniform interface to numerical center construction and table updates.
A local procedure has access only to the runtime input, a certified
stored table and the indicated command parameters. All mathematical
weight prefixes and untruncated polynomial data are ghost arguments.
-/

noncomputable section
namespace UCost.RCost
open WScaling WScaling.Polynomial
export _root_.RCost (Problem Snapshot output pack twice view Path doubles)

variable {d a : ℕ} {S : Spec} {X : Type} {χ : X → S.I}
    {n : X → ℕ} (E : Env S χ)

def Access (u : (x : X) → Weight (n x)) : Prop :=
  ∀ {Y : Type} {σ : Y → X} {D : Env S (χ ∘ σ)}, From E σ D →
    ∀ (i : (y : Y) → Fin (n (σ y))), N D (fun y => (i y).val) →
      I D (fun y => u (σ y) (i y))

variable (a : ℕ) (enc : ∀ i, S.k i → Val (S.K i)) (q : (x : X) → Problem d (S.k (χ x)))

def Boot : Prop :=
  ∃ θ : (x : X) → Fin (q x).n → S.k (χ x),
    P E (fun x => (q x).code a (enc (χ x)) (fun _ => 0) (q x).start (θ x)) ∧
      ∀ x, (q x).good (q x).h (fun _ => 0) (q x).start (θ x)

def Achieve (r : X → ℕ) (p : (x : X) → Weight (q x).n)
    (s : (x : X) → State (q x).n (S.k (χ x))) : Prop :=
  ∃ θ : (x : X) → Fin (q x).n → S.k (χ x),
    P E (fun x => (q x).code a (enc (χ x)) (p x) (s x) (θ x)) ∧
      ∀ x, (q x).good (r x) (p x) (s x) (θ x)

def Digits : Prop :=
  ∀ {Y : Type} {σ : Y → X} {D : Env S (χ ∘ σ)}, From E σ D →
    ∀ (r : Y → ℕ) (p : (y : Y) → Weight (q (σ y)).n)
      (s : (y : Y) → State (q (σ y)).n (S.k (χ (σ y)))) (θ : (y : Y) → Fin (q (σ y)).n → S.k (χ (σ y)))
      (i : (y : Y) → Fin (q (σ y)).n) (e : Y → ℤ),
      N D r → (∀ y, r y ≤ (q (σ y)).h) → N D (fun y => (i y).val) → I D e →
      P D (fun y => (q (σ y)).code a (enc (χ (σ y))) (p y) (s y) (θ y)) →
      (∀ y, Valid (terms (q (σ y)).F) (p y) (s y)) →
      (∀ y, (q (σ y)).good (r y) (p y) (s y) (θ y)) →
      (∀ y, Legal d (s y) (.digit (i y) (e y))) →
      Achieve D a enc (fun y => q (σ y)) r (fun y => change (p y) (i y) (e y))
        (fun y => step d (i y) (e y) (s y))

def Cut : Prop :=
  ∀ {Y : Type} {σ : Y → X} {D : Env S (χ ∘ σ)}, From E σ D →
    ∀ (r : Y → ℕ) (p : (y : Y) → Weight (q (σ y)).n)
      (s : (y : Y) → State (q (σ y)).n (S.k (χ (σ y)))) (θ : (y : Y) → Fin (q (σ y)).n → S.k (χ (σ y))),
      N D r → (∀ y, r y ≤ (q (σ y)).h) →
      P D (fun y => (q (σ y)).code a (enc (χ (σ y))) (p y) (s y) (θ y)) →
      (∀ y, Valid (terms (q (σ y)).F) (p y) (s y)) →
      (∀ y, (q (σ y)).good (r y) (p y) (s y) (θ y)) →
      (∀ y, Legal d (s y) .cut) →
      Achieve D a enc (fun y => q (σ y)) r p
        (fun y => trim (budget (q (σ y)).n d) (s y))

def Width : Prop :=
  ∃ b : X → ℕ, Bits E b ∧
    ∀ x ops p s θ, Path (terms (q x).F) d (q x).h (q x).target ops p s →
      (q x).good (doubles ops) p s θ →
      ((q x).code a (enc (χ x)) p s θ).height (S.H (χ x)) ≤ b x

structure Protocol : Prop where
  labels : N E (fun x => (q x).n)
  length : N E (fun x => (q x).h)
  read : Access E (fun x => (q x).target)
  boot : Boot E a enc q
  digits : Digits E a enc q
  cut : Cut E a enc q
  width : Width E a enc q

end UCost.RCost

end

/-
Costed assumptions are stable on families with additional readable
data. In particular the same local code is valid at every iteration.
-/

noncomputable section
namespace UCost.RCost
open _root_.RCost WScaling WScaling.Polynomial

variable {d a : ℕ} {S : Spec} {X Y : Type} {χ : X → S.I}
    {E : Env S χ} {σ : Y → X} {D : Env S (χ ∘ σ)} {enc : ∀ i, S.k i → Val (S.K i)}
    {q : (x : X) → Problem d (S.k (χ x))} {n : X → ℕ} {v : (x : X) → Weight (n x)}

theorem Access.comp (h : Access E v) (e : From E σ D) :
    Access D (fun y => v (σ y)) :=
  fun a i hi => h (e.trans a) i hi

theorem Protocol.comp (h : Protocol E a enc q) (e : From E σ D) :
    Protocol D a enc (fun y => q (σ y)) := by
  refine ⟨h.labels.comp e,h.length.comp e,fun z i hi => h.read (e.trans z) i hi,?_,?_,?_,?_⟩
  · obtain ⟨θ,hp,hg⟩ := h.boot
    exact ⟨fun y => θ (σ y),hp.comp e,fun y => hg (σ y)⟩
  · exact fun z => h.digits (e.trans z)
  · exact fun z => h.cut (e.trans z)
  · obtain ⟨b,hb,hg⟩ := h.width
    exact ⟨_,hb.comp e,fun y => hg (σ y)⟩

theorem Width.here (h : Width E a enc q) :
    ∃ b, Bits E b ∧ ∀ x ops z, (q x).Here a (enc (χ x)) ops z → z.height (S.H (χ x)) ≤ b x := by
  obtain ⟨b,hb,hg⟩ := h
  refine ⟨b,hb,?_⟩
  rintro x ops z ⟨p,s,θ,hp,he,rfl⟩
  exact hg x ops p s θ hp he

def Copies (S : Spec) (a d : ℕ) (enc : ∀ i, S.k i → Val (S.K i)) : Prop :=
  ∀ {X : Type} {χ : X → S.I} {E : Env S χ} {n : X → ℕ} (b : (x : X) → Snapshot (n x) a d (S.k (χ x))),
    N E n → N E (fun x => (b x).prec) → P E (fun x => pack (enc (χ x)) (b x)) →
    P E (fun x => pack (enc (χ x)) (twice (b x)))

theorem path_prec (b : (x : X) → State (q x).n (S.k (χ x)))
    (hn : N E (fun x => (q x).n))
    (hp : ∀ x, (b x).prec ≤ 2 * budget (q x).n d) :
    Small E (fun x => (b x).prec.toNat) := by
  apply ((Small.const 2).mul ((hn.small.mul (.const d)).add (.const 1))).mono
  intro x
  have hh := hp x
  unfold budget at hh
  exact Int.toNat_le.mpr (by simp; omega)

end UCost.RCost

end

/-
The numerical interface to the augmented weight vector and final
degree. The result consists of a presence bit and a signed integer.
-/

noncomputable section
namespace UCost.RCost
open _root_.RCost WScaling

theorem bit_cost {S : Spec} {X : Type} {χ : X → S.I} {E : Env S χ} {p x : X → ℤ}
    (hp : I E p) (hx : I E x) : I E (fun y => bit (p y) (x y)) :=
  I.branch (hp.le hx) (.const 1) (I.branch (hx.le hp.neg) (.const (-1)) (.const 0))

theorem tail_cost {S : Spec} {X : Type} {χ : X → S.I} {E : Env S χ} {p x : X → ℤ}
    (hp : I E p) (hx : I E x) : I E (fun y => tail (p y) (x y)) :=
  hx.sub (hp.mul (bit_cost hp hx))

variable {S : Spec} {X : Type} {χ : X → S.I} {E : Env S χ}

theorem target_cost {n m N : X → ℕ} {w : (x : X) → Weight (n x)}
    (hn : UCost.N E n) (hw : Access E w) (hb : I E (fun x => barrier (w x) (N x))) :
    Access E (fun x => target (w x) (m x) (N x)) := by
  intro Y σ D e i hi
  apply I.split (hi.lt (hn.comp e))
  · intro Z τ U f h
    let j := fun z => (⟨(i (τ z)).val,h z⟩ : Fin (n (σ (τ z))))
    have hu := hw (e.trans f) j (hi.comp f)
    exact hu.neg.congr fun z => (target_left (h z)).symm
  · intro Z τ U f h
    have hb' := hb.comp (e.trans f)
    exact (((I.const 2).mul hb').add (.const 1)).congr fun z => (target_right (h z)).symm

theorem output_cost {threshold μ : X → ℤ} (hb : I E threshold) (hm : I E μ) :
    P E (fun x => output (S.K (χ x)) (answer (threshold x) (μ x))) := by
  apply P.split (hb.lt hm)
  · intro Y σ D e h
    exact ((P.lit 0).pair (I.const 0).code).congr fun y => by
      rw [answer,if_pos (h y),output]
  · intro Y σ D e h
    exact ((P.lit 1).pair (hm.comp e).neg.code).congr fun y => by
      rw [answer,if_neg (h y),output]

end UCost.RCost

end

/-
Polynomial-cost generation of powers of two, signed digits and the
maximum absolute input weight. All large values use signed integer
registers. Loop counters and array indices are small natural numbers.
-/

noncomputable section
namespace UCost.RCost
open _root_.RCost WScaling

variable {S : Spec} {X : Type} {χ : X → S.I} {E : Env S χ}
  {h i n : X → ℕ} {x : X → ℤ} {w : (y : X) → Weight (n y)}

theorem place_cost (hh : N E h) : I E (fun y => place (h y)) := by
  apply P.loop hh (a := fun _ j => .int (place j))
  · exact (I.const 1).congr fun _ => by simp [place]
  · intro Y σ D e j hj hlt v
    have hv : I D (fun y => place (j y)) := v
    exact (hv.mul (.const 2)).congr fun _ => by simp [place,pow_succ]
  · exact ⟨_,(hh.small.bits.add (.const 2)),fun _ j hj =>
      (place_width j).trans (Nat.add_le_add_right hj _)⟩

theorem peel_cost (hh : N E h) (hi : N E i) (hx : I E x)
    (hle : ∀ y, i y ≤ h y) (hbound : ∀ y, (x y).natAbs < 2^(h y)) :
    I E (fun y => peel (h y) (x y) (i y)) := by
  apply P.loop hi (a := fun y j => .int (peel (h y) (x y) j))
  · exact hx
  · intro Y σ D e j hj hlt v
    have hv : I D (fun y => peel (h (σ y)) (x (σ y)) (j y)) := v
    exact tail_cost (place_cost ((hh.comp e).sub (hj.add (.const 1)))) hv
  · exact ⟨_,hh.small.bits.add (.const 2),fun y j hj =>
      peel_width (hbound y) (hj.trans (hle y))⟩

theorem signs_cost (hh : N E h) (hi : N E i)
    (hw : Access E w) (hbound : ∀ y, narrow (h y) (w y)) (hle : ∀ y, i y ≤ h y)
    (j : (y : X) → Fin (n y)) (hj : N E (fun y => (j y).val)) :
    I E (fun y => signs (h y) (w y) (i y) (j y)) := by
  have hx := hw (From.refl E) j hj
  exact bit_cost (place_cost (hh.sub (hi.add (.const 1))))
    (peel_cost hh hi hx hle (fun y => hbound y (j y)))

theorem norm_cost (hn : N E n) (hw : Access E w)
    (hh : N E h) (hbound : ∀ y, narrow (h y) (w y)) :
    I E (fun y => (norm (w y) : ℤ)) := by
  have hp : I E (fun y => prefixMax (w y) (n y)) := by
    apply P.loop hn (a := fun y j => .int (prefixMax (w y) j))
    · exact (I.const 0).code
    · intro Y σ D e j hj hlt v
      have hv : I D (fun y => prefixMax (w (σ y)) (j y)) := v
      have hx := hw e (fun y => ⟨j y,hlt y⟩) hj
      exact (hv.max hx.abs).congr fun y => (prefixMax_step _ _ (hlt y)).symm
    · exact ⟨_,hh.small.bits.add (.const 2),fun y j _ => prefixMax_width (hbound y) j⟩
  exact hp.congr fun _ => prefixMax_end _

theorem barrier_cost {M : X → ℕ} (hn : N E n) (hM : N E M) (hw : Access E w)
    (hh : N E h) (hbound : ∀ y, narrow (h y) (w y)) :
    I E (fun y => barrier (w y) (M y)) :=
  hM.cast.mul (norm_cost hn hw hh hbound)

end UCost.RCost

end

/-
One actual doubling and the boot/cut adapters for the abstract table
protocol. The mathematical center witnesses a fact about the output
of a fixed program.
-/

noncomputable section
namespace UCost.RCost
open _root_.RCost WScaling WScaling.Polynomial

variable {d a : ℕ} {S : Spec} {X : Type} {χ : X → S.I}
    {E : Env S χ} {enc : ∀ i, S.k i → Val (S.K i)} {q : (x : X) → Problem d (S.k (χ x))} {j : X → ℕ}

namespace Protocol

theorem begin_run (g : Protocol E a enc q) :
    HasRun E (fun x => (q x).Here a (enc (χ x)) ((q x).boundary 0)) := by
  obtain ⟨θ,hθ,hg⟩ := g.boot
  exact ⟨_,hθ,fun x => (q x).begin_ok a (enc (χ x)) (hg x)⟩

theorem twice_run (g : Protocol E a enc q) (hc : Copies S a d enc)
    (hj : ∀ x, j x < (q x).h)
    (hz : HasRun E (fun x => (q x).Here a (enc (χ x)) ((q x).boundary (j x)))) :
    HasRun E (fun x => (q x).Here a (enc (χ x)) ((q x).inside (j x) 0)) := by
  obtain ⟨z,hz,hdata⟩ := hz
  choose p s θ hx using hdata
  let b := fun x => view a d (q x).F (p x) (s x) (θ x)
  have hv : P E (fun x => pack (enc (χ x)) (b x)) := hz.congr fun x => (hx x).2.2
  have hp : N E (fun x => (b x).prec) :=
    ⟨hv.snd.fst,path_prec s g.labels (fun x => (hx x).1.precision.2)⟩
  exact ⟨_,hc b g.labels hp hv,fun x =>
    (q x).twice_ok a (enc (χ x)) (hj x) (hx x).1 (hx x).2.1⟩

theorem cut_run (g : Protocol E a enc q) (hj : N E j)
    (hz : HasRun E (fun x => (q x).Here a (enc (χ x)) ((q x).inside (j x) (q x).n))) :
    HasRun E (fun x => (q x).Here a (enc (χ x)) ((q x).boundary (j x+1))) := by
  obtain ⟨z,hz,hdata⟩ := hz
  simp only [_root_.RCost.Problem.inside,inner_end] at hdata
  choose p s θ hx using hdata
  let r := fun x => (q x).h - (j x+1)
  have hr : N E r := g.length.sub (hj.add (.const 1))
  have hv : P E (fun x => (q x).code a (enc (χ x)) (p x) (s x) (θ x)) :=
    hz.congr fun x => (hx x).2.2
  have hg (x : X) : (q x).good (r x) (p x) (s x) (θ x) := by
    have he := (hx x).2.1
    rw [doubles,doubles_outer] at he
    exact he
  obtain ⟨θ',hc,hm⟩ := g.cut (From.refl E) r p s θ hr (fun _ => Nat.sub_le _ _) hv
    (fun x => (hx x).1.valid) hg (fun x => (hx x).1.legal)
  refine ⟨_,hc,fun x => ⟨_,_,θ' x,(hx x).1.advance (q x).bounded,?_,rfl⟩⟩
  rw [_root_.RCost.Problem.boundary,doubles_outer]
  exact hm x

end Protocol
end UCost.RCost

end

/-
The one-digit trajectory. Digit generation uses the pointwise input
weight access and the loop indices. No array of all previous weights
is required.
-/

noncomputable section
namespace UCost.RCost.Protocol
open _root_.RCost WScaling WScaling.Polynomial

variable {d a : ℕ} {S : Spec} {X : Type} {χ : X → S.I}
    {E : Env S χ} {enc : ∀ i, S.k i → Val (S.K i)} {q : (x : X) → Problem d (S.k (χ x))} {j i : X → ℕ}

theorem digit_run (g : Protocol E a enc q)
    (hj : N E j) (hjl : ∀ x, j x < (q x).h)
    (hi : N E i) (hil : ∀ x, i x < (q x).n)
    (hz : HasRun E (fun x => (q x).Here a (enc (χ x)) ((q x).inside (j x) (i x)))) :
    HasRun E (fun x => (q x).Here a (enc (χ x)) ((q x).inside (j x) (i x+1))) := by
  obtain ⟨z,hz,hdata⟩ := hz
  let l := fun x => (⟨i x,hil x⟩ : Fin (q x).n)
  let r := fun x => (q x).h - (j x+1)
  let e := fun x => signs (q x).h (q x).target (j x) (l x)
  have hr : N E r := g.length.sub (hj.add (.const 1))
  have he : I E e :=
    signs_cost g.length hj g.read (fun x => (q x).small) (fun x => (hjl x).le) l hi
  have hdata' (x : X) :
      (q x).Here a (enc (χ x)) (.digit (l x) (e x) :: (q x).inside (j x) (i x+1)) (z x) := by
    have hx : (q x).Here a (enc (χ x)) ((q x).inside (j x) (i x)) (z x) := hdata x
    rw [_root_.RCost.Problem.inside,inner_step _ _ _ (hil x)] at hx
    exact hx
  choose p s θ hx using hdata'
  have hv : P E (fun x => (q x).code a (enc (χ x)) (p x) (s x) (θ x)) :=
    hz.congr fun x => (hx x).2.2
  have hg (x : X) : (q x).good (r x) (p x) (s x) (θ x) := by
    have hu := (hx x).2.1
    rw [doubles,_root_.RCost.Problem.inside,doubles_inner] at hu
    exact hu
  obtain ⟨θ',hc,hm⟩ := g.digits (From.refl E) r p s θ l e hr (fun _ => Nat.sub_le _ _) hi he hv
    (fun x => (hx x).1.valid) hg (fun x => (hx x).1.legal)
  refine ⟨_,hc,fun x => ⟨_,_,θ' x,(hx x).1.advance (q x).bounded,?_,rfl⟩⟩
  rw [_root_.RCost.Problem.inside,doubles_inner]
  exact hm x

end UCost.RCost.Protocol

end

/-
The actual nested bounded loops. Both are uniform over the input
family. The inner body is one signed update. The outer body consumes
one binary digit, including doubling and precision trimming.
-/

noncomputable section
namespace UCost.RCost.Protocol
open _root_.RCost WScaling WScaling.Polynomial

variable {d a : ℕ} {S : Spec} {X : Type} {χ : X → S.I}
    {E : Env S χ} {enc : ∀ i, S.k i → Val (S.K i)} {q : (x : X) → Problem d (S.k (χ x))} {j : X → ℕ}

theorem fits (g : Protocol E a enc q) (n : X → ℕ)
    (ops : (x : X) → ℕ → List (WScaling.Op (q x).n)) :
    Loop.Fits E n (fun x i => (q x).Here a (enc (χ x)) (ops x i)) := by
  obtain ⟨b,hb,hg⟩ := g.width.here
  exact ⟨b,hb,fun x i _ z hz => hg x (ops x i) z hz⟩

theorem round_run (g : Protocol E a enc q) (hc : Copies S a d enc)
    (hj : N E j) (hjl : ∀ x, j x < (q x).h)
    (hz : HasRun E (fun x => (q x).Here a (enc (χ x)) ((q x).boundary (j x)))) :
    HasRun E (fun x => (q x).Here a (enc (χ x)) ((q x).boundary (j x+1))) := by
  apply g.cut_run hj
  let mid := fun x => (q x).inside (j x)
  apply P.iterate g.labels (fun x i => (q x).Here a (enc (χ x)) (mid x i))
    (g.twice_run hc hjl hz) (g.fits _ mid)
  intro Y σ D e i hi hil z hv hs
  exact (g.comp e).digit_run (hj.comp e) (fun y => hjl (σ y)) hi hil ⟨z,hv,hs⟩

theorem all (g : Protocol E a enc q) (hc : Copies S a d enc) :
    HasRun E (fun x => (q x).Here a (enc (χ x)) ((q x).boundary (q x).h)) := by
  let edge := fun x => (q x).boundary
  apply P.iterate g.length (fun x j => (q x).Here a (enc (χ x)) (edge x j))
    g.begin_run (g.fits _ edge)
  intro Y σ D e j hj hjl z hv hs
  exact (g.comp e).round_run hc hj hjl ⟨z,hv,hs⟩

theorem execute (g : Protocol E a enc q) (hc : Copies S a d enc) :
    ∃ μ : X → ℤ, I E μ ∧ ∀ x, IsMin (terms (q x).F) (q x).target (μ x) := by
  obtain ⟨z,hz,hs⟩ := g.all hc
  refine ⟨fun x => (z x).fst.asZ,?_,fun x => (q x).end_ok a (enc (χ x)) (hs x)⟩
  apply hz.fst.congr
  intro x
  obtain ⟨p,s,θ,hp,hg,he⟩ := hs x
  change (z x).fst = .int (z x).fst.asZ
  rw [he]
  rfl

end UCost.RCost.Protocol

end

/-
Doubling over the encoded sparse snapshot copies even layers and
sets odd layers to zero. Each old layer is addressed directly at
the same sparse row. The old center handle is reused.
-/

noncomputable section
namespace UCost.RCost
open _root_.RCost UCost.Sparse

variable {d a : ℕ} {S : Spec} {X : Type} {χ : X → S.I}
    [Work S] {E : Env S χ} {n p : X → ℕ}

theorem even_layers (T : (x : X) → Space a d (n x) (p x) (S.k (χ x)))
    (hn : N E n) (hp : N E p)
    (ht : P E (fun x => UCost.Sparse.pack (enc (S.H (χ x))) (T x))) :
    P E (fun x => UCost.Sparse.pack (enc (S.H (χ x))) (twiceTable (T x))) := by
  unfold UCost.Sparse.pack at ht ⊢
  apply buildCube (hn.add (.const 1))
  intro Y σ D e r hr
  have h₁ := readCube (ht.comp e) hr
  apply buildCube (N.const (d+1))
  intro Z τ U g v hv
  have h₂ := readCube (h₁.comp g) hv
  apply P.vec ((N.const 2).mul (hp.comp (e.trans g)))
  intro W ρ V l j hj
  apply P.split ((hj.mod (.const 2)).eq (.const 0))
  · intro A φ M f hy
    let i := fun x => (⟨(j (φ x)).val/2,by
      have he := (j (φ x)).isLt
      omega⟩ : Fin (p (σ (τ (ρ (φ x))))))
    have hi : N M (fun x => (i x).val) := (hj.comp f).div (.const 2)
    apply (h₂.get_comp (l.trans f) i hi).congr
    intro x
    rw [twiceTable,if_pos (hy x)]
  · intro A φ M f hy
    apply (F.zero (E := M)).code.congr
    intro x
    rw [twiceTable,if_neg (hy x)]
    rfl

theorem copies (S : Spec) [Work S] (a d : ℕ) :
    Copies S a d (fun i => enc (S.H i)) := by
  intro X χ E n b hn hp hb
  have hm : I E (fun x => (b x).mu) := hb.fst
  have ht : P E (fun x => UCost.Sparse.pack (enc (S.H (χ x))) (b x).table) := hb.snd.snd.snd
  exact ((I.const 2).mul hm).code.pair
    (((N.const 2).mul hp).code.pair
      (hb.snd.snd.fst.pair (even_layers (fun x => (b x).table) hn hp ht)))

end UCost.RCost

end

/-
Costed reduction from determinant degree to the two table-update
operations. There is no need for an oracle for the empty determinant,
an isolated monomial, or a final field-to-integer conversion.
-/

noncomputable section
namespace UCost.RCost
open _root_.RCost WScaling WScaling.Polynomial

export _root_.RCost (Policy job)

variable {d a : ℕ} {S : Spec} {X : Type} {χ : X → S.I}
    [Work S] {E : Env S χ}

theorem compute {n m h : X → ℕ} (hd : 1 ≤ d)
    (C : (x : X) → Square (m x) (S.k (χ x))) (A : (x : X) → Fin (n x) → Square (m x) (S.k (χ x)))
    (ha : ∀ x i, (A x i).rank ≤ d) (w : (x : X) → Weight (n x))
    (hw : ∀ x, narrow (h x) (w x))
    (π : (x : X) → Policy d (pencil (C x) (augment (A x))).det)
    (hn : N E n) (hm : N E m) (hh : N E h) (ha' : Access E w) :
    let q := fun x => job hd (C x) (A x) (ha x) (w x) (h x) (hw x) (π x)
    Boot E a (fun i => enc (S.H i)) q → Digits E a (fun i => enc (S.H i)) q → Cut E a (fun i => enc (S.H i)) q → Width E a (fun i => enc (S.H i)) q →
    ∃ z : X → Option ℤ, P E (fun x => output (S.K (χ x)) (z x)) ∧
      ∀ x, Degree (weightedPencil (C x) (A x) (w x)).det (z x) := by
  intro q boot digits cut width
  have hb := barrier_cost hn hm ha' hh hw
  have hp : Protocol E a (fun i => enc (S.H i)) q := by
    refine ⟨hn.add (hm.mul hm),(hh.add hm).add (.const 2),?_,boot,digits,cut,width⟩
    exact target_cost (m := fun x => m x*m x) hn ha' hb
  obtain ⟨μ,hμ,hmin⟩ := hp.execute (copies S a d)
  exact ⟨_,output_cost hb hμ,fun x => degree (hmin x)⟩

end UCost.RCost

end

/-
Construction and access for the stored numerical state. Reading the
representation and bounding its intrinsic working-field height are
separate requirements in the cost calculus.
-/

noncomputable section
namespace UCost.RCost
open _root_.RCost WScaling WScaling.Polynomial

variable {d a : ℕ} {S : Spec} {X Y : Type} {χ : X → S.I}
    [Work S] {E : Env S χ} {σ : Y → X} {D : Env S (χ ∘ σ)} {n B : X → ℕ}
    {θ : (x : X) → Fin (n x) → S.k (χ x)} {b : (x : X) → Snapshot (n x) a d (S.k (χ x))}

theorem center_read (hp : P E (fun x => pack (enc (S.H (χ x))) (b x)))
    (hb : Bits E B) (hθ : ∀ x i, hgt (S.H (χ x)) ((b x).center i) ≤ B x) :
    Center E (fun x => (b x).center) := by
  intro Y σ D e i hi
  have hv : P E (fun x => .vec (n x) (fun j => enc (S.H (χ x)) ((b x).center j))) :=
    hp.snd.snd.fst
  exact ⟨hv.get_comp e i hi,(hb.comp e).mono fun _ => hθ _ _⟩

theorem table_read (hn : N E n) (hp : P E (fun x => pack (enc (S.H (χ x))) (b x)))
    (hb : Bits E B) (ht : ∀ x i α, hgt (S.H (χ x)) ((b x).table i α) ≤ B x) :
    UCost.Sparse.Data E (fun x => (b x).table) :=
  UCost.Sparse.data_of_pack hn hp.snd.snd.snd hb ht

theorem pack_cost (hn : N E n) (hm : I E (fun x => (b x).mu))
    (hp : N E (fun x => (b x).prec)) (hc : Center E (fun x => (b x).center))
    (ht : UCost.Sparse.Data E (fun x => (b x).table)) :
    P E (fun x => pack (enc (S.H (χ x))) (b x)) :=
  hm.code.pair (hp.code.pair ((hc.pack hn).pair (ht.pack hn hp)))

end UCost.RCost

end

/-
Uniform polynomial upper bounds for the complete packed table.
These are mathematical bounds on a live loop variable. The cost
calculus separately charges the temporary storage of every operation.
-/

noncomputable section
namespace UCost.RCost
open _root_.RCost WScaling WScaling.Polynomial

variable {S : Spec} {X : Type} {χ : X → S.I} [Work S]
    {E : Env S χ} {m n h B U : X → ℕ} {a d : ℕ}

omit [Work S] in
theorem height_bits (hn : Bits E n) (hm : Bits E m) (hb : Bits E B) :
    Bits E (fun x => heightBound (n x) (m x) (B x)) := by
  have hc : Bits E (fun x => clearBound (n x) (m x) (B x)) :=
    (Bits.const 2).add ((((hn.add (.const 1)).mul (hm.mul hm)).add hn).mul hb)
  have hv := (Bits.const 2).add (hm.mul hc)
  exact (((((hv.add ((hv.add (.const 2)).add hm)).add (.const 2)).add
    ((hn.add (.const 1)).mul hm)).add (.const 2)).add (hm.mul hm)).add (hv.add hv)

export _root_.RCost (cap cap_le stateWidth state_width heightBound)

omit [Work S] in
theorem width_bits (d : ℕ) (hn : Small E n) (hh : Small E h)
    (hb : Bits E B) (hu : Bits E U) :
    Bits E (fun x => stateWidth (n x) (h x) d (B x) (U x)) := by
  have hp : Small E (fun x => cap (n x) d) :=
    (Small.const 2).mul ((hn.mul (.const d)).add (.const 1))
  have hg : Small E (fun x => quota (n x) (h x)) := hh.mul (hn.add (.const 2))
  exact (((Bits.const (nb (d+1))).add hg.bits).add (.const 2)).max
    (hp.nb.bits.max ((hn.nb.bits.max hb).max (UCost.Sparse.bound_bits hn hp hu)))

variable {q : (x : X) → Problem d (S.k (χ x))}

theorem width_of_cells (hn : Small E (fun x => (q x).n)) (hh : Small E (fun x => (q x).h))
    (hb : Bits E B) (hu : Bits E U)
    (hc : ∀ x r p s θ, (q x).good r p s θ → ∀ i, hgt (S.H (χ x)) (θ i) ≤ B x)
    (ht : ∀ x p s θ, (∀ i, hgt (S.H (χ x)) (θ i) ≤ B x) →
      ∀ i α, hgt (S.H (χ x)) ((view a d (q x).F p s θ).table i α) ≤ U x) :
    Width E a (fun i => enc (S.H i)) q := by
  refine ⟨_,width_bits d hn hh hb hu,?_⟩
  intro x ops p s θ hp hg
  have he := hc x _ _ _ _ hg
  exact state_width hp he (ht x p s θ he)

end UCost.RCost

end

/-
Reading a live table for an affine determinant. The height inputs
refer only to entries of the pencil and the current center. No
knowledge of the actual selected monomials or exponents is required.
-/

noncomputable section
namespace UCost.RCost
open _root_.RCost WScaling WScaling.Polynomial

variable {S : Spec} {X : Type} {χ : X → S.I} [Work S]

export _root_.RCost (augment_bound)

variable {E : Env S χ} {n m B : X → ℕ} {a d : ℕ}
    {C : (x : X) → Square (m x) (S.k (χ x))}
    {A : (x : X) → Fin (n x) → Square (m x) (S.k (χ x))}
    {θ : (x : X) → Fin (n x) → S.k (χ x)} {p : (x : X) → Weight (n x)}
    {s : (x : X) → State (n x) (S.k (χ x))}

theorem table_data (hn : N E n) (hm : N E m) (hb : Bits E B)
    (hc : ∀ x i j, hgt (S.H (χ x)) (C x i j) ≤ B x)
    (ha : ∀ x l i j, hgt (S.H (χ x)) (A x l i j) ≤ B x)
    (hθ : ∀ x i, hgt (S.H (χ x)) (θ x i) ≤ B x)
    (hp : P E (fun x => pack (enc (S.H (χ x))) (view a d (pencil (C x) (A x)).det (p x) (s x) (θ x)))) :
    UCost.Sparse.Data E (fun x =>
      (view a d (pencil (C x) (A x)).det (p x) (s x) (θ x)).table) :=
  table_read hn hp (height_bits hn.small.bits hm.small.bits hb)
    (fun x => cell_bound (hc x) (ha x) (hθ x) a d (p x) (s x))

theorem packed_input (hn : N E n) (hm : N E m) (hb : Bits E B)
    (hc : ∀ x i j, hgt (S.H (χ x)) (C x i j) ≤ B x)
    (ha : ∀ x l i j, hgt (S.H (χ x)) (A x l i j) ≤ B x)
    (hθ : ∀ x i, hgt (S.H (χ x)) (θ x i) ≤ B x)
    (hs : ∀ x, (s x).prec ≤ 2 * budget (n x) d)
    (hp : P E (fun x => pack (enc (S.H (χ x))) (view a d (pencil (C x) (A x)).det (p x) (s x) (θ x)))) :
    I E (fun x => (s x).mu) ∧ N E (fun x => (s x).prec.toNat) ∧ Center E θ ∧
    UCost.Sparse.Data E (fun x =>
      (view a d (pencil (C x) (A x)).det (p x) (s x) (θ x)).table) := by
  refine ⟨hp.fst,⟨hp.snd.fst,?_⟩,center_read hp hb hθ,table_data hn hm hb hc ha hθ hp⟩
  exact ((Small.const 2).mul ((hn.small.mul (.const d)).add (.const 1))).mono
    (fun x => cap_le (hs x))

end UCost.RCost

end

/-
Uniform costed binary scaling for an affine pencil with a bounded
rank per label. The remaining local obligations are the numerical
initialization, digit and cut rules, together with a height bound on
good centers. The solver proves both the computed Laurent degree and
the time and peak bounds of a single fixed program.
-/

noncomputable section
namespace UCost.RCost
open _root_.RCost WScaling WScaling.Polynomial

variable {S : Spec} {X : Type} {χ : X → S.I} [Work S]
    {E : Env S χ} {n m h B : X → ℕ} {a d : ℕ}

theorem solve (hd : 1 ≤ d)
    (C : (x : X) → Square (m x) (S.k (χ x))) (A : (x : X) → Fin (n x) → Square (m x) (S.k (χ x)))
    (ha : ∀ x i, (A x i).rank ≤ d) (w : (x : X) → Weight (n x))
    (hw : ∀ x, narrow (h x) (w x))
    (π : (x : X) → Policy d (pencil (C x) (augment (A x))).det)
    (hn : N E n) (hm : N E m) (hh : N E h) (ha' : Access E w)
    (hb : Bits E B) (hc : ∀ x i j, hgt (S.H (χ x)) (C x i j) ≤ B x)
    (hu : ∀ x l i j, hgt (S.H (χ x)) (A x l i j) ≤ B x)
    (hθ : ∀ x r p s θ, (π x).good r p s θ → ∀ i, hgt (S.H (χ x)) (θ i) ≤ B x) :
    let q := fun x => job hd (C x) (A x) (ha x) (w x) (h x) (hw x) (π x)
    Boot E a (fun i => enc (S.H i)) q → Digits E a (fun i => enc (S.H i)) q → Cut E a (fun i => enc (S.H i)) q →
    ∃ z : X → Option ℤ, P E (fun x => output (S.K (χ x)) (z x)) ∧
      ∀ x, Degree (weightedPencil (C x) (A x) (w x)).det (z x) := by
  intro q boot digits cut
  apply compute hd C A ha w hw π hn hm hh ha' boot digits cut
  have hd' : Small E (fun x => (q x).n) := hn.small.add (hm.small.mul hm.small)
  have hr : Small E (fun x => (q x).h) := (hh.small.add hm.small).add (.const 2)
  have hl := height_bits hd'.bits hm.small.bits (hb.max (.const 2))
  apply width_of_cells hd' hr hb hl hθ
  intro x p s θ ht i α
  have ha₁ (l i j) := (hu x l i j).trans (le_max_left (B x) 2)
  exact cell_bound (fun i j => (hc x i j).trans (le_max_left _ _))
    (augment_bound (le_max_right _ _) ha₁)
    (fun i => (ht i).trans (le_max_left _ _)) a d p s i α

end UCost.RCost

end

/-! An input is a pair of a proof-world field index and a physical pencil.
Only the latter is supplied to the program. -/
noncomputable section
namespace UCost.RCost
open WScaling WScaling.Polynomial

variable {S : Spec} {d : ℕ}

structure Lift (S : Spec) [Work S] (φ : ∀ i, S.K i →+* S.k i) : Prop where
  code : ∀ {X : Type} {χ : X → S.I} {E : Env S χ} {a : (x : X) → S.K (χ x)},
    P E (fun x => .fld (a x)) → P E (fun x => enc (S.H (χ x)) (φ (χ x) (a x)))
  height : ∀ i a, hgt (S.H i) (φ i a) ≤ S.H i a + 2

theorem Lift.read [Work S] {φ : ∀ i, S.K i →+* S.k i} (l : Lift S φ)
    {X : Type} {χ : X → S.I} {E : Env S χ} {a : (x : X) → S.K (χ x)}
    (h : P E (fun x => .fld (a x))) : F E (fun x => φ (χ x) (a x)) :=
  ⟨l.code h, (h.bits.add (.const 2)).mono fun _ => l.height _ _⟩

namespace Raw
export _root_.RCost.Raw (matrix rank_lift)

abbrev Input (S : Spec) (d : ℕ) := (i : S.I) × _root_.RCost.Raw d (S.K i)

def env (S : Spec) (d : ℕ) : Env S (Sigma.fst (β := fun i => _root_.RCost.Raw d (S.K i))) where
  size x := x.2.size
  bits x := x.2.bits (S.H x.1)
  data x := x.2.encode
  le _ := Nat.le_add_right ..
  fiber x _ h := x.2.bits_eq h
  fit := ⟨1,fun x => by rw [pow_one]; exact x.2.encode_height _⟩

theorem n_cost (S : Spec) (d : ℕ) : N (env S d) (fun x => x.2.n) :=
  ⟨(P.input _).fst, (Small.self _).mono fun x =>
    show x.2.n ≤ x.2.size by unfold _root_.RCost.Raw.size; omega⟩

theorem m_cost (S : Spec) (d : ℕ) : N (env S d) (fun x => x.2.m) :=
  ⟨(P.input _).snd.fst, (Small.self _).mono fun x =>
    show x.2.m ≤ x.2.size by unfold _root_.RCost.Raw.size; omega⟩

theorem header_cost (S : Spec) (d : ℕ) : N (env S d) (fun x => x.2.header) :=
  ⟨(P.input _).snd.snd.fst, (Small.self _).mono fun x =>
    show x.2.header ≤ x.2.size by unfold _root_.RCost.Raw.size; omega⟩

theorem weight_access (S : Spec) (d : ℕ) : Access (env S d) (fun x => x.2.w) := by
  intro Y σ D e i hi
  have a : P (env S d) (fun x => .vec x.2.n fun j => .int (x.2.w j)) :=
    (P.input _).snd.snd.snd.fst
  exact a.get_comp e i hi

theorem peak_bits (S : Spec) (d : ℕ) :
    Bits (env S d) (fun x => x.2.peak (S.H x.1) + 2) :=
  ((Bits.self _).add (.const 2)).mono fun x =>
    show x.2.peak (S.H x.1) + 2 ≤ x.2.bits (S.H x.1) + 2 by unfold _root_.RCost.Raw.bits; omega

variable [Work S] {φ : ∀ i, S.K i →+* S.k i}

theorem mat_lift (l : Lift S φ) {X : Type} {χ : X → S.I} {E : Env S χ} {m : X → ℕ}
    {M : (x : X) → Square (m x) (S.K (χ x))} (h : P E (fun x => matrix (M x))) :
    Mat E (fun x => (M x).map (φ (χ x))) := by
  intro Y σ D e i j hi hj
  unfold matrix at h
  exact l.read ((h.get_comp e i hi).get (i := j) hj)

theorem C_cost (d : ℕ) (l : Lift S φ) :
    Mat (env S d) (fun x => x.2.C.map (φ x.1)) :=
  mat_lift (E := env S d) (M := fun x => x.2.C) l (P.input _).snd.snd.snd.snd.fst

theorem A_cost (l : Lift S φ) {Y : Type} {σ : Y → Input S d} {D : Env S (Sigma.fst ∘ σ)}
    (e : From (env S d) σ D) (i : (y : Y) → Fin (σ y).2.n)
    (hi : N D (fun y => (i y).val)) :
    Mat D (fun y => ((σ y).2.A (i y)).map (φ (σ y).1)) := by
  have a : P (env S d) (fun x => .vec x.2.n fun j => matrix (x.2.A j)) :=
    (P.input _).snd.snd.snd.snd.snd
  intro Z τ U h u v hu hv
  exact mat_lift l (a.get_comp e i hi) h u v hu hv

theorem C_bound (l : Lift S φ) (x : Input S d) (i j : Fin x.2.m) :
    hgt (S.H x.1) (x.2.C.map (φ x.1) i j) ≤ x.2.peak (S.H x.1) + 2 :=
  (l.height _ _).trans (Nat.add_le_add_right (x.2.C_le _ i j) _)

theorem A_bound (l : Lift S φ) (x : Input S d) (i : Fin x.2.n) (a b : Fin x.2.m) :
    hgt (S.H x.1) ((x.2.A i).map (φ x.1) a b) ≤ x.2.peak (S.H x.1) + 2 :=
  (l.height _ _).trans (Nat.add_le_add_right (x.2.A_le _ i a b) _)

end Raw
end UCost.RCost

end

/-
Reduction to one physical machine. The Resolver hypothesis is an
algorithm over the chosen working field. Discharging that hypothesis
retains all time and peak estimates for the very same run.
-/

noncomputable section
namespace UCost.RCost
open WScaling WScaling.Polynomial
export _root_.RCost (narrow Degree)

variable {S : Spec} [Work S] {d D : ℕ}

def Resolver (S : Spec) [Work S] (d : ℕ) : Prop :=
  ∀ {X : Type} {χ : X → S.I} {E : Env S χ} {n m h B : X → ℕ}
    (C : (x : X) → Square (m x) (S.k (χ x))) (A : (x : X) → Fin (n x) → Square (m x) (S.k (χ x)))
    (w : (x : X) → Weight (n x)),
    N E n → N E m → N E h → Mat E C →
    (∀ {Y : Type} {σ : Y → X} {U : Env S (χ ∘ σ)}, From E σ U →
      ∀ i : (y : Y) → Fin (n (σ y)), N U (fun y => (i y).val) →
        Mat U (fun y => A (σ y) (i y))) →
    (∀ x i, (A x i).rank ≤ d) → (∀ x, narrow (h x) (w x)) → Access E w →
    Bits E B →
    (∀ x i j, hgt (S.H (χ x)) (C x i j) ≤ B x) →
    (∀ x i a b, hgt (S.H (χ x)) (A x i a b) ≤ B x) →
    ∃ z : X → Option ℤ, P E (fun x => output (S.K (χ x)) (z x)) ∧
      ∀ x, Degree (weightedPencil (C x) (A x) (w x)).det (z x)

def Machine (S : Spec) (d : ℕ) : Prop :=
  ∃ (p : Prog) (c t : ℕ), ∀ i, ∀ x : _root_.RCost.Raw d (S.K i), ∃ z : Option ℤ,
    (p.run (S.H i) x.encode).out = output (S.K i) z ∧
    Degree (weightedPencil x.C x.A x.w).det z ∧
    (p.run (S.H i) x.encode).time ≤ (x.size + 2)^c ∧
    (p.run (S.H i) x.encode).peak ≤ (x.bits (S.H i) + 2)^t

theorem Resolver.machine {φ : ∀ i, S.K i →+* S.k i}
    (r : Resolver S D) (l : Lift S φ) (hd : d ≤ D) :
    Machine S d := by
  obtain ⟨z,⟨p,hp,⟨c,hc⟩,⟨t,ht⟩⟩,hz⟩ :=
    r (E := Raw.env S d) (fun x => x.2.C.map (φ x.1)) (fun x i => (x.2.A i).map (φ x.1))
      (fun x => x.2.w) (Raw.n_cost S d) (Raw.m_cost S d) (Raw.header_cost S d)
      (Raw.C_cost d l) (fun e i hi => Raw.A_cost l e i hi)
      (fun x i => (Raw.rank_lift (φ x.1) x.2 i).trans hd) (fun x => x.2.bound)
      (Raw.weight_access S d) (Raw.peak_bits S d) (Raw.C_bound l) (Raw.A_bound l)
  exact ⟨p,c,t,fun i x =>
    ⟨z ⟨i,x⟩, hp ⟨i,x⟩, (_root_.RCost.determinant_map (φ i) x.w x.C x.A _).mp
      (hz ⟨i,x⟩), hc ⟨i,x⟩, ht ⟨i,x⟩⟩⟩

end UCost.RCost

end
