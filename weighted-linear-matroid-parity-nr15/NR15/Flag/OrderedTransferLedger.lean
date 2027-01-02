import NR15.Flag.OrderedWing
import NR15.Flag.OrderedCenters

/-! Future-mark transfer on an actual ledger, allowing arbitrary
simultaneous leading replacements in its array of outputs. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs
open NR15.Root.Tags NR15.Tier.Tree
open scoped Classical
variable {F : Type} [Field F] {N : ℕ}
  {p s : Fin N → ℤ} {h : Fin N → Pile F}
  {U H : Type} {D : Skew.Family F (Fin N) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin N)}
  {L : Type} [DecidableEq L]
  {z : Layer R p s h P} {q : z.Tops → Tagged F (Fin N) L}
  {k : H} {T : Set H} {i : Fin N}


open NR15.Root Submodule
variable {K : Type} {τ : Reprice.Task K N}
    {A : Matrix (Fin N) (Fin N) F} {f : L → K} {pay : L → ℤ}
    {Q : H → Tagged F (Fin N) L}


open Pf.Tag.Setting
namespace TF
variable [Fintype L] [DecidableEq F]
    (d : ↥(TF.Children z k) → Ledger F N L) (b : ↥(TF.Children z k))

variable {d b}
    {r : Report d} {rev : Revision r} {ls : Fin r.seq.length → Finset L}
    {own : z.Tops → Set L}
    (saved : Loaded R s p h P) (odd : ∀ i, s i % 2 = 1)
    (forgetful : (fun i => forget (q i)) = z.parts)
    (snd : Sound (Recover.restore z.split q z.boss P) T R.hub) (m : k ∈ T)
    (old : Sound q (z.boss ⁻¹' T) z.hubs.hub)
    (acct : Account q (z.boss ⁻¹' T) pay own)
    (good : ∀ i, (d i).Valid (q i.val) (z.hubs.hub i.val) (Drain.before R p h) s)
    {j : Fin N}
    (member : j ∈ stems z b.val) (diff : j ≠ R.hub k)
    {heavy : Cells d → Prop}
    (heads : ∀ i, heavy (pole d b i))
    (priority : Priority (input d) (post d) (start d) (order d) r.seq heavy)
local notation "A₀" => Drain.before R p h (R.hub k)
local notation "B₀" => Drain.before R p h (z.hubs.hub b.val)
local notation "P₀" => Drain.before R p h
local notation "M₀" => Recover.restore z.split q z.boss P
local notation "Result" => adjustedLedger z k (coords d) r.seq rev.cols r.tint r.price ls
local notation "W₀" => Wing d b


structure Transfer (d : ↥(TF.Children z k) → Ledger F N L) (b : ↥(TF.Children z k))
    (q : z.Tops → Tagged F (Fin N) L) (own : z.Tops → Set L)
    {r : Report d} (rev : Revision r) (ls : Fin r.seq.length → Finset L)
    (u : Wing d b → Fin r.seq.length) : Prop where
  primary : ∀ i, Primary r.seq (pole d b i) (u i)
  follows : ∀ i j, ordinal d b i < ordinal d b j → u i < u j
  order : ∀ (B : Finset L) {hit : Prop}, markedOn own B b.val →
    ∀ x : Leg (Recover.restore z.split q z.boss P) R.hub k B,
    ∀ (i : Wing d b) (width : ℕ),
      (hit → Visit (input d) (post d) (start d) r.seq
        (pole d b) (ordinal d b) u (grade d b)
        (P₀ (R.hub k)) (P₀ (z.hubs.hub b.val)) i width) →
      ∃ y : Leg q z.hubs.hub b.val (partID own B b.val),
        Advance width (marks (Children z k) own B b.val).card hit
          (Leg.earlier ((d b).prior (index d b i)) y)
          (Leg.earlier ((adjustedLedger z k (coords d) r.seq rev.cols r.tint r.price ls).prior (u i)) x)

include saved odd forgetful snd m old acct good member diff heads priority in
theorem transfer_ledger (rev : Revision r) (ls : Fin r.seq.length → Finset L) :
    ∃ u, Transfer d b q own rev ls u := by
  have boxes₀ := boxes good
  have a := atlas good odd forgetful
  obtain ⟨_,pos,paint,_,sort,primary,tint,_,g⟩ := local_view saved odd forgetful snd m
    old acct boxes₀ a costed (colored good) member diff heads priority r.normal
      (fun i => (good i).priced)
  have y := grade_unique d b (q:=q) (good b) tint
  subst paint
  refine ⟨Subtype.val ∘ pos,primary,fun i j e => (reverse_lt (f:=Subtype.val) (i:=pos j) (j:=pos i)).mp (sort i j e),?_⟩
  intro B hit mark x i width v
  obtain ⟨y,w⟩ := (g B hit mark x).1 i width v
  refine ⟨y,?_⟩
  rw [wing_prior d b i,rev.adapt.out (χ:=r.tint) (u:=r.price) (label:=ls) z k (pos i)] at w
  exact w

end TF
end NR15.Flag.Ordered
