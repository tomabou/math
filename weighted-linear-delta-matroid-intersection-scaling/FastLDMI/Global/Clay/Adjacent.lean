import FastLDMI.Global.Clay.Accept

/-! # Compatibility of ranks on an ordinary slot of two successive levels -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Clay
open Polar Bundle Arms Arbor Finder Badge Pulse Small Isle Spoke
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P : Input V K} {B L M A : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C D : Finset V} {N H R γ β : ℕ} {h i j : V} {e : U → V} {g : W → V} {k b c : U} {r : W}
    {φ : V → K}  {u : Record U K} {w : Record W K}
    {a : Axis U} {v : Axis V} {s : Slots U} {X Y : Info V K} {y z : V → K}
    {t : U → K}
    {l : List V} {C' : Finset V} {f : V → ℕ} {m : V → V} {o : V → Engine V K}
    {J F : Matrix U U K} {l₀ : ℤ} {n : ℕ}

    {Z : V → Spoke.Cell V K} {ind : V → U} {op : Heavy.Machine U K}
    {D₀ : Finset U}
    {ι : V → W} {d : List U} {D' : List (W → K)} {i' j' p : U} {F' : Matrix W V K}
    {w₀ : Sheet V U W K} {solver : Heavy.Solver U K}
    {ω : Axis W} {p₀ : Press.Layout U W} {src : (U → K) → ℕ → K}

open Delivery
variable {gift : Gift V W K} {S : Finset ℕ} {lo : Finset V}
    {G' E' : Matrix W V K} {Z' : Info V K} {σ τ : Stage W K} {raw : W → V}


def quote (X : Info V K) (b : Bool) (i : V) : ℤ :=
  if b then (X.height i : ℤ) else X.price i

structure Accord (ι : V → W) (C D : Finset V) (X Y : Info V K) (s : Stage W K) : Prop where
  active : s.active = C.image ι
  thin : ∀ r, s.span r → ∃ i ∈ D, r = ι i
  input : ∀ b, ∀ i ∈ C, s.order b (ι i) = quote X b i
  output : ∀ b, ∀ i ∈ C, ∀ j ∈ C, s.span (ι i) → s.span (ι j) →
    (s.order b (ι i) ≤ s.order b (ι j) ↔ quote Y b i ≤ quote Y b j)

theorem Accord.link {W' : Info V K} (a : Accord ι D lo X Y σ) (b : Accord ι C D Z' W' τ) (sub : D ⊆ C)
    (e : ∀ p, ∀ i ∈ D, quote Y p i = quote Z' p i) : Adjacent σ τ := by
  constructor
  · intro r s t
    constructor
    · rw [a.active,b.active];exact fun g => by obtain ⟨i,x,rfl⟩ := mem_image.mp g;exact mem_image_of_mem _ (sub x)
    intro m
    obtain ⟨i,v,rfl⟩ := b.thin _ ⟨m,t⟩
    rw [a.active]; exact mem_image_of_mem _ v
  intro p i j si sj ti tj
  obtain ⟨i,z,rfl⟩ := b.thin _ ti
  obtain ⟨j,w,rfl⟩ := b.thin _ tj
  rw [a.output p i z j w si sj,e _ _ z,e _ _ w,b.input _ _ (sub z),b.input _ _ (sub w)]

variable (t₀ : Installed γ H C h w₀ X Y s op u p src p₀ gift)
    (v₀ : Good γ C h ι w₀)
include t₀

theorem Installed.up : gift.up = (emitted w₀ X s op u p p₀).1 := congrArg Prod.fst t₀.run
theorem Installed.down : gift.down = (emitted w₀ X s op u p p₀).2 := congrArg Prod.snd t₀.run

theorem Installed.live : gift.up.active = p₀.liveSet := by rw [t₀.up];rfl

theorem Installed.span {r : W} :
    gift.up.span r ↔ ∃ i, r = p₀.live i ∧ i ∉ op.special := by
  rw [t₀.up]; exact Press.span t₀.assigned.toPlaced

theorem Installed.start (b : Bool) (i : U) :
    gift.up.order b (p₀.live i) = quote X b (w₀.e i) := by
  rw [t₀.up]
  change Press.order p₀ s (X.price ∘ w₀.e) b (p₀.live i) = _
  rw [Press.live_order t₀.assigned.toPlaced,t₀.frame.height];rfl

theorem Installed.external {i : U} (m : i ∉ op.special) :
    Y.height (w₀.e i) = op.height i ∧ Y.price (w₀.e i) = X.price (w₀.e i) - w₀.len := by
  have e : i ≠ w₀.k := fun u => m (u.symm ▸ t₀.core.blank)
  have q := congrFun t₀.fork.rates i
  exact ⟨by rw [t₀.fork.stamp.height,if_neg e,t₀.valid.ranks],
    by simpa [grow,e,t₀.valid.level _ m] using q⟩

theorem Installed.ordered (b : Bool) {i j : U} (z : i ∉ op.special) (w : j ∉ op.special) :
    gift.up.order b (p₀.live i) ≤ gift.up.order b (p₀.live j) ↔
      quote Y b (w₀.e i) ≤ quote Y b (w₀.e j) := by
  rw [t₀.start,t₀.start]
  cases b with
  | false => simp [quote,(t₀.external z).2,(t₀.external w).2]
  | true =>
    have t := t₀.valid.stable _ w _ z
    rw [t₀.frame.height] at t
    simpa [quote,(t₀.external z).1,(t₀.external w).1] using (not_congr t).symm

include v₀

theorem Installed.address : p₀.live = ι ∘ w₀.e := t₀.assigned.live.trans v₀.live

theorem Installed.align : Accord ι C (part C w₀.x.m (w₀.e w₀.b)) X Y gift.up := by
  constructor
  · rw [t₀.live,← range_eq v₀.span,image_image,← t₀.address v₀]
    ext r
    simp only [Press.Layout.liveSet,mem_filter,mem_univ,true_and,mem_image]
    constructor
    · intro z; exact ⟨_,z⟩
    rintro ⟨i,rfl⟩;rw [t₀.assigned.left i]
  · intro r z
    obtain ⟨i,rfl,m⟩ := t₀.span.mp z
    have u := not_ne_iff.mp (mt (t₀.core.outside i) m)
    refine ⟨w₀.e i,mem_part.mpr ⟨v₀.span.mem i,?_⟩,congrFun (t₀.address v₀) i⟩
    rw [← t₀.frame.hub,u]
  · intro p i z
    obtain ⟨i,rfl⟩ := v₀.span.fill _ z
    rw [← show p₀.live i = ι (w₀.e i) from congrFun (t₀.address v₀) i,t₀.start]
  intro p i z j w a b
  obtain ⟨i,rfl⟩ := v₀.span.fill _ z
  obtain ⟨j,rfl⟩ := v₀.span.fill _ w
  rw [← show p₀.live i = ι (w₀.e i) from congrFun (t₀.address v₀) i,
    ← show p₀.live j = ι (w₀.e j) from congrFun (t₀.address v₀) j] at *
  have t (i : U) (g : gift.up.span (p₀.live i)) : i ∉ op.special := by
    obtain ⟨j,e,v⟩ := t₀.span.mp g
    exact t₀.assigned.left.injective e ▸ v
  exact t₀.ordered p (t _ a) (t _ b)

end
end FastLDMI.Global.Clay
