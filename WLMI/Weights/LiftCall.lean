import WLMI.Height.DropDense
import WLMI.Uniformity.TwinFlag

/-! # A certified numerical call in a chosen block of residuals -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI

/-- The selected implementation, its agreement across scalar types, and
its mathematical and resource specifications. The implementation stays
available as data so that higher levels can generate this exact code. -/
structure Realizer {α : Type u} (uniform valid : α → Prop) where
  program : α
  joint : uniform program
  cert : valid program

end WLMI

namespace WLMI.Flag
open LV Function
variable {K : Type} [Field K] [DecidableEq K] {n m l t b c q r s a : ℕ}
  {P Q : Policy} {g : Range} {ρ : ℝ}

def liftFee (n l t q e : ℕ) := 80000*(n+1)^2+200*n*l+3*t+20*q+20*e
def liftRisk (n : ℕ) := 40*(n+1)^3
def liftTape (n l : ℕ) := 10*(n+1)*(l+1)

def CallBound (n l : ℕ) (P : Policy) (g : Range)
    (t b c : ℕ) :=
  Realizer (fun p : ∀ o : Twin.World, Call o.El n l => coherent% p) fun p => ∀ o, Computes (p o) P g t b ∧ (p o).cost ≤ c

def CutBound (n l : ℕ) (P : Policy) (g : Range)
    (s t b c : ℕ) :=
  Realizer (fun p : ∀ o : Twin.World, Return o.El n l => coherent% p) fun p => ∀ o, Reduces (p o) P g s t b ∧ (p o).cost ≤ c

def CallBound.weaken {t' b' c' : ℕ} (h : CallBound n l P g t b c)
    (ht : t ≤ t') (hb : b ≤ b') (hc : c ≤ c') : CallBound n l P g t' b' c' := by
  let packet := h
  let p := packet.program
  have hc₀ : coherent% p := packet.joint
  have he := packet.cert
  refine ⟨p,hc₀,fun o => ?_⟩
  obtain ⟨hp,hc'⟩ := he o
  refine ⟨⟨?_⟩,hc'.trans hc⟩
  intro z A w x y ρ hs hr hx hw
  exact (hp.run z A w x y ρ hs hr hx hw).loosen ht hb

def CutBound.weaken {s' t' b' c' : ℕ} (h : CutBound n l P g s t b c)
    (hs : s' ≤ s) (ht : t ≤ t') (hb : b ≤ b') (hc : c ≤ c') :
    CutBound n l P g s' t' b' c' := by
  let packet := h
  let p := packet.program
  have hc₀ : coherent% p := packet.joint
  have he := packet.cert
  refine ⟨p,hc₀,fun o => ?_⟩
  obtain ⟨hp,hc'⟩ := he o
  refine ⟨⟨?_⟩,hc'.trans hc⟩
  intro z A w x y ρ hz hr hx hw hd
  exact (hp.run z A w x y ρ hz hr hx hw (hd.trans hs)).loosen ht hb

theorem Admits.map {w : Wt n} (h : Admits g ρ w) (f : Fin m → Fin n) :
    Admits g ρ (w ∘ f) := by
  cases g with
  | none => trivial
  | some g => exact fun i => h (f i)

theorem Lift.compatible {A : Family K (n+m)} {w : Wt (n+m)} {x y : Colors (n+m)}
    {u : Reply K (n+m)} (h : FitsPolicy P Q (n+m) q) (hr : 0 ≤ ρ)
    (hu : Worked A w x y u (max (amp Q.span*ρ) ρ)
      (amp Q.error*ρ + 2*ρ) (amp q*ρ - (amp Q.error*ρ + 2*ρ))) :
    Advance P A w x y ρ u := by
  refine ⟨_,_,hu.weaken ?_ le_rfl le_rfl,?_,?_⟩
  · exact max_le (mul_le_mul_of_nonneg_right h.room hr) (le_mul_of_one_le_left hr (amp_one _))
  · have := amp_pos Q.error; positivity
  · linarith only [mul_le_mul_of_nonneg_right h.gap hr]

theorem lift_ok (T : Glass K (n+m) a) (hn : 0 < n+m) (hs : n+m+(n+m) < 2^l)
    (h : FitsPolicy P Q (n+m) q) {p : Call K n l} (hp : Computes p Q g t b) :
    Reduces (sorted hn (Height.Local.denseCall T p q Q.error)) P g n
      (liftFee (n+m) l a q Q.error + t) (liftRisk (n+m) + b) := by
  constructor
  intro z A w x y ρ hz hr hx hw ho
  let f := desc K hn w
  have ht := desc_tail (K:=K) hn ho
  have hm : 2^q*ρ*(2*n:ℝ) ≤ amp Q.margin*ρ := by
    have hu : amp q*(2*n:ℝ) ≤ amp Q.margin :=
      le_trans (by have := amp_pos q; gcongr; omega) h.space
    unfold amp at hu ⊢
    linarith only [mul_le_mul_of_nonneg_right hu hr]
  have hh : amp P.debt*ρ + m*ρ ≤ amp Q.debt*ρ := by
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ hr
    exact le_trans (by gcongr; omega) h.loss
  have he := Height.Local.denseCall_ok (p:=p) (e:=Q.error) (h:=y ∘ f) (L:=amp Q.span*ρ)
    (r:=t) (b:=b) T q hz (by omega) (Aim.label hx f) hr ht hm
    (fun D hD => hp.run z D _ _ _ ρ hz hr (hD.relax hh)
      (hw.map (f ∘ lo m)))
  have ha := sorted_ok hn (a:=x) (A:=A) (w:=w) (h:=y) he
  exact ha.weaken (fun _ hu => Lift.compatible h hr hu)
    (by unfold Height.Local.denseWork liftFee; ring_nf; omega) le_rfl

def CallBound.liftAt (hp : CallBound s l Q g t b c)
    (T : ∀ o : Twin.World, Glass o.El n a) (hT : coherent% T)
    (hn : 0 < n) (hl : n+n < 2^l) (h : FitsPolicy P Q n q) (m : ℕ) (dims : s+m=n) :
    CutBound n l P g s (liftFee n l a q Q.error + t) (liftRisk n + b) (c+liftTape n l) := by
  subst n
  let packet := hp
  let p := packet.program
  have ep : coherent% p := packet.joint
  have hh := packet.cert
  refine ⟨fun o => sorted hn (Height.Local.denseCall (T o) (p o) q Q.error),?_,fun o => ?_⟩
  · together [hT,ep]
  obtain ⟨hu,he⟩ := hh o
  exact ⟨lift_ok (T o) hn hl h hu,(Height.Local.denseCall_cost (T o) (p o) q Q.error).trans (Nat.add_le_add he le_rfl)⟩

def CallBound.lift (hp : CallBound s l Q g t b c)
    (T : ∀ o : Twin.World, Glass o.El n a) (hT : coherent% T)
    (hn : 0 < n) (hl : n+n < 2^l) (h : FitsPolicy P Q n q) (hs : s ≤ n) :
    CutBound n l P g s (liftFee n l a q Q.error + t) (liftRisk n + b) (c+liftTape n l) :=
  hp.liftAt T hT hn hl h (n-s) (Nat.add_sub_of_le hs)

end WLMI.Flag
