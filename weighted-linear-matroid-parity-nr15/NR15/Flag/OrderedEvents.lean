import NR15.Flag.OrderedSpot
import NR15.Flag.OrderedLane

/-! Each locally issued target belongs to the valuation lane, one of
four price lanes, or the projected pivot lane. All use the same
actual restriction of the future mark. -/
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

variable {B : Finset L} {t : ℤ} {u : Wing d b → Fin r.seq.length} {i₀ : Wing d b}
  (tr : Transfer d b q own rev ls u)
  (marked : markedOn own B b.val)
  (active : Drain.active R h k)
  (unique : Subsingleton (Leg q z.hubs.hub b.val (partID own B b.val)))
  {width : ℕ} {hit : Prop}
  (x : Leg (Recover.restore z.split q z.boss P) R.hub k B)
  (y : Leg q z.hubs.hub b.val (partID own B b.val))
local notation "depth" => ((Prod.fst (h (R.hub k)) : ℕ) : ℤ)
local notation "cost" => Finset.card (marks (Children z k) own B (Subtype.val b))

local notation "low" => spot (R:=z.hubs) P₀ t (d b) (index d b i₀) y
local notation "top" => spot (R:=R) p (t+depth) Result (u i₀) x



variable (c : Braid r.seq (pole d b) (ordinal d b) u)
    (term : ∀ i < c.n, Finishes (input d) (post d) (start d) r.seq (pole d b (c.item i)))
    (q₀ : ∀ i < c.n, solid (wages d) (grade d b (c.item i)) (c.q i))
    {j₀ : ℕ} {X : ∀ i, Fin (d i).n → Fin N → F}

def tracks (c : Braid r.seq (pole d b) (ordinal d b) u)
    (width : ℕ) (i : Wing d b) :=
  ∃ j < c.stack.1, c.lane (grade d b) A₀ B₀ width j ∧ c.within j i

def atPrice (c : Braid r.seq (pole d b) (ordinal d b) u)
    (j : ℕ) (i : Wing d b) :=
  j < c.stack.1 ∧ c.payByPrice (grade d b) A₀ B₀ j ∧
      grade d b i = grade d b (c.route.entry j)

def atPivot (i : Wing d b) :=
  A₀ ≤ grade d b i ∧ grade d b i ≤ p (R.hub k)+depth

include tr marked unique term q₀ in
theorem follows (l : 0 < width) (g : hit → tracks c width i₀) :
    Marks.moves low top width cost hit := by
  apply step_order tr marked unique x y
  intro e
  obtain ⟨j,m,d,t⟩ := g e
  exact c.visits_lane term (fun i h => c.source_price (s:=wages _)
    (fun a => ⟨_,r.fee a⟩) q₀ h) m t l d

include tr saved odd forgetful snd m old acct good marked active unique in
theorem pay_price (g : hit → atPrice c j₀ i₀) : Marks.paid low top cost hit := by
  apply step_charge saved odd forgetful snd m old acct good tr marked active unique x y
  intro e
  obtain ⟨_,d,q⟩ := g e
  rcases c.by_price d q with e₀|h
  · have v := upper_price (R:=R) (p:=p) (h:=h) k
    left; omega
  exact Or.inr h

include tr saved odd forgetful snd m old acct good marked active unique in
theorem pay_pivot (g : hit → atPivot i₀) : Marks.paid low top cost hit :=
  step_charge saved odd forgetful snd m old acct good tr marked active unique x y
    (fun e => Or.inl (g e))

include tr in
theorem pivot_needed (showing : ∀ i, Shadow.Shows z.hubs (Drain.before R p h) s i.val (d i) (X i))
    (g : Shadow.correction X rev (u i₀) ≠ 0) : atPivot i₀ := by
  have v := Shadow.interval showing (u i₀) g
  rw [stable tr] at v
  exact v

end TF
end NR15.Flag.Ordered
