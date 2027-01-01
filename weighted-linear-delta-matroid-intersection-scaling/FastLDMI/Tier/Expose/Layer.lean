import FastLDMI.Tier.Expose.Map

/-! # Width-limited walk with unchanged storage and original tags -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Expose
open Polar Bundle Arbor Motion Port Sectional Traverse
noncomputable section
variable {V U W K : Type} [DecidableEq V] [Fintype V] [Field K]
  [DecidableEq W] [Fintype W] [DecidableEq U] [Fintype U]
  {P Q : Book V K} {Y Z : Bin V K} {L M N : Polar.Change V K}
  {X A B : Matrix V V K} {x y : Traverse.State V K} {c d : V → Prop} {h i j : V}
  {q : V → ℤ} {e : U → V} {C D J : Finset V}
  {m n a b s R : ℕ} {δ l : ℤ} {s₀ : Traverse.Entry V K}
  {v : Axis V} {u : Store V K} {z : Traverse.View V K} {f : V → K}
  {c₀ : V → Twig V K} {u₀ : Bed V K} {es : List (Traverse.Entry V K)}
  {g k τ : V → V} {T : Balance.Agenda V} {ξ : WeakPrice.Base V K}


structure Layer (m s : ℕ) (δ : ℤ) (P : Book V K) (Y : Bin V K) (D J : Finset V)
    (x : Traverse.State V K) (L : Polar.Change V K) : Prop where
  bank : Batch.SameBank All Y x.bank
  start : Cache P x.bank All (blank x) L
  clip : Trim m x
  guard : Safe δ x
  history : Trail.History m D P.mate P.pay Y x
  reach : ∀ i ∈ J, Flux.Readable (Service.toDepth m s) x i ∨
    Flux.Readable (Service.toDepth m s) x (P.mate i)

theorem layer (w : Tiny.Quote m s R P Q Y u L D J) :
    Layer m s (R*s : ℕ) P Y D J (beginFrom u Y) L :=
  ⟨fun _ _ => ⟨rfl,rfl,rfl⟩,Tiny.cut w.cache,begin_trim w.normal,
    begin_safe w.clear,w.history,w.shallow⟩

namespace Layer
variable (p : Layer m s δ P Y D J x L)
include p

theorem openAt (o : Opens s a b P x L h l z N) :
    Layer m s δ P Y D J (descend x h l z) (splice x.m h L N) :=
  ⟨p.bank.trans (stored_bank o.opened o.plain),o.cache,trim_below o.opened o.plain p.clip,
    safe_below o.opened o.plain p.guard,p.history.step (.openAt o.opened),
    fun i t => (p.reach i t).imp (readable o.opened o.plain) (readable o.opened o.plain)⟩

theorem cache : Cache P Y All (blank x) L := p.bank.symm.cache p.start

theorem normal : Normal m Y All (blank x) := by
  intro i a
  exact ((final_trim p.clip) i a).same (p.start.stored i a) (p.bank.symm.sub fun _ _ => trivial)

theorem clear (w : Traverse.Valid (policy s) x a b) :
    Clear Y All (blank x) (δ-s) := p.bank.symm.clear (final_safe p.guard w)

theorem tags : Trail.History m D P.mate P.pay Y (beginFrom (blank x) Y) :=
  ⟨fun _ u => (p.bank.owner trivial).symm.trans (p.history.free _ u),
    fun _ _ _ _ => rfl,p.history.tags⟩

end Layer
end
end FastLDMI.Tier.Expose
