import FastLDMI.Global.Tape.Debt

/-! # Reversing a chain retains the compiler invariants -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Global.Tape
open Finder Finder.Heavy Finder.Inventory Finder.Pressure Delivery Pulse
noncomputable section

variable {V U W K A B : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W] [DecidableEq K]
    {v : Axis V} {e : Axis U} {w : Axis W} {s t : Stage U K}
    {l r z : Pack U K} {S : Finset ℕ} {M m a c d β γ R n i : ℕ}
    {T : MM.Seed} {H : List Tag}

structure Mirror (s t : Stage U K) : Prop where
  keys : s.keys = t.keys
  active : s.active = t.active
  order : s.order = t.order
  test : s.test = t.test
  width : s.width = t.width

abbrev Twin (l r : Pack U K) := List.Forall₂ Mirror l r.reverse

theorem stage_mirror (D : Press.Layout V U) (k : V) (s : Slots V) (q : V → ℤ)
    (a l : ℤ) (m : Heavy.Machine V K) (η : V → K) :
    Mirror (Press.stage D k s q a l m η false) (Press.stage D k s q a l m η true) :=
  ⟨rfl,rfl,rfl,Press.stage_same ..,by rw [Press.width,Press.width]⟩

theorem Mirror.adjacent {p q : Stage U K} (a : Mirror s t) (b : Mirror p q)
    (z : Adjacent s p) : Adjacent q t := by
  unfold Adjacent Stage.span
  rw [← a.keys,← a.active,← a.order,← b.keys,← b.active,← b.order]
  exact ⟨fun i h g => (z.1 i g h).symm,fun d i j w u v r =>
    (z.2 d i j v r w u).symm⟩

theorem chain (h : List.Forall₂ Mirror l r) (a : l.IsChain Adjacent) :
    r.IsChain (fun s t => Adjacent t s) := by
  induction h with
  | nil => exact .nil
  | @cons s t l r z f ih =>
    cases f with
    | nil => simp
    | cons p q =>
      obtain ⟨c,d⟩ := List.isChain_cons_cons.mp a
      exact List.isChain_cons_cons.mpr ⟨z.adjacent p c,ih d⟩

theorem twin_data (h : List.Forall₂ Mirror l r) :
    l.map Stage.test = r.map Stage.test ∧ mass l = mass r := by
  induction h with
  | nil => exact ⟨rfl,rfl⟩
  | cons z _ ih =>
    simp only [List.map_cons,z.test,ih.1]
    exact ⟨trivial,congrArg₂ (· + ·) z.width ih.2⟩

theorem Twin.charge (h : Twin l r) :
    stock S M a l = stock S M a r ∧ mass l = mass r := by
  obtain ⟨q,z⟩ := twin_data h
  rw [List.map_reverse] at q
  have t : mass r.reverse = mass r := by simp [mass,weighted]
  exact ⟨opposite_stock q,z.trans t⟩

theorem Twin.valid (h : Twin l r) (z : Suitable M R γ S l) (w : ∀ t ∈ r, Cheap γ S t) :
    Suitable M R γ S r := by
  have g := chain h z.ordered
  rw [List.isChain_reverse] at g
  have k := h.length_eq
  rw [List.length_reverse] at k
  exact ⟨g,w,k ▸ z.few⟩

end
end FastLDMI.Global.Tape
