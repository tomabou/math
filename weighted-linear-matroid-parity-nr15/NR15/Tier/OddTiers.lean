import NR15.Tier.OddOrder
/-! The ordinary odd call gives exactly a tier basis on a full
dictionary cell. Its length is twice the number of real pairs. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Deal
open NR53 NR53.Skew NR53.Phys NR53.Branched NR53.Wedge NR15.Root.Tags
open NR15.Digit NR15.Tier.SignedTerminal
open Finset Classical Matrix Module
variable {F : Type} [Field F] [DecidableEq F] {x : Hand F}
  {n : ℕ} {j : Fin n} {f : Axis x ↪ Fin n} {price : Fin n → ℤ}
  {Y : Matrix (Fin n) (Fin n) F} {W : Fin n → Fin n → F} {a : Alt Y}
  {raw : Selection (pairs x) → Channel F (Fin n)}
  {T : Selection (pairs x) → Option (Axis x) → F} {σ : ℝ}

namespace Screen
variable (q : Screen x j f price a W raw)
include q
theorem displayed (t : Trials x j f price Y W raw T)
    (p : Positive x (Y.submatrix f f)) (s : Passes F σ)
    {y : Output} (o : (p.test s).Correct y)
    (d : column x = probe j f W)
    (h : ∀ i l, W (f i) l ≠ 0 → l ∈ Set.range f)
    (inj : Function.Injective (extend (F:=F) W)) :
    Tiers F (display F j f ∘ raw) Finset.card (labels (pairs x) y) := by
  have l : ∀ V, Response F (check x (Y.submatrix f f) (column x) V) (T V) := d.symm ▸ t.line
  obtain ⟨key,b,c,e⟩ := p.selected_profiles s o l
  obtain ⟨i,r⟩ := q.centre
  obtain ⟨L,k⟩ := t.left i r h inj
  have g := greedy_map_of_left (publish j f W) L (v:=T) k key
  have ord (V U : Selection (pairs x)) (nz : (publish j f W ∘ T) V ≠ 0) (e : key V < key U) :
      toll x V ≤ toll x U ∧ (toll x V = toll x U → U.card ≤ V.card) :=
    p.refine s c l V U (fun v => nz (by rw [Function.comp_apply,v,map_zero])) e
  have top := q.full
  rw [t.exact] at top ⊢
  have y := full_tiers b.strict t.lower top (fun V U nz _ le => (ord V U nz le).1)
    (projected_order (w:=Finset.card) b.strict (fun V U nz le => (ord V U nz le).2))
  apply y.transfer _ o.inj
  have sub (A : Set (Selection (pairs x))) : Set.range (Subtype.val : A → _) = A := by ext; simp
  rw [sub,g]
  exact e.symm

theorem total {I : Type} [Fintype I] {L : I → Selection (pairs x)}
    (u : Tiers F (display F j f ∘ raw) Finset.card L) :
    Fintype.card I = 2*pairs x := by
  have e := u.complete 0
  simp only [above,Nat.zero_le,Set.ofPred_true,Set.image_univ,q.full] at e
  have w := linearIndependent_iff_card_eq_finrank_span.mp u.independent
  rw [Set.finrank,e,finrank_top,finrank_pi] at w
  simpa [Axis,mul_comm] using w

end Screen

namespace Parcel
variable {r p : ℕ} {S : Selection r} {τ : Reprice.Task (Ordinary.Name p S) n}
  {U H : Type} {D : Family F (Fin n) U} {R : Hubs D H} {m : Fin n → Prop}
  {k : Pillar R m} {o : Fin p → Pillar R m} {fee : Fin p → ℤ}
  {g : Fin (pairs x) ↪ Fin p} {s : Fin n → ℤ}
  {v : Pillar R m → Selection p → Channel F (Fin n)}

theorem tiers (d : Parcel x τ k o fee f g) (q : Pure R m price s fee o v)
    {I : Type} {L : I → Selection (pairs x)}
    (t : Tiers F (fun V : Selection (pairs x) => v k (V.map g)) Finset.card L) :
    Tiers F (v k) Finset.card (fun i => (L i).map g) := by
  refine ⟨t.independent,fun b => le_antisymm (above_comp_le _ _ _ _ _) (above_le ?_)⟩
  intro V h
  by_cases w : ∀ i ∈ V, o i = k
  · obtain ⟨V,rfl⟩ := d.all V w
    have e : (Finset.card ∘ fun i => (L i).map g) = Finset.card ∘ L := by
      ext; simp
    rw [e]
    rw [card_map] at h
    exact (t.complete b).symm ▸
      mem_above (w:=Finset.card) (y:=V) F (fun V : Selection (pairs x) => v k (V.map g)) h
  push Not at w
  rw [q.outside _ _ w]
  exact Submodule.zero_mem _

end Parcel

end NR15.Tier.Deal
