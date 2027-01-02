import NR15.Flag.MarkSpot

/-! The numerical primary identifier carries its own adjusted
price. The neighboring retirement witnesses are determined by
their respective label restrictions. -/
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

def spot {B : Finset L} (p : Fin N → ℤ) (t : ℤ) (d : Ledger F N L) (i : Fin d.n)
    (x : Leg Q R.hub k B) : Marks.Spot :=
  ⟨Leg.earlier (d.prior i) x,p (R.hub k) + t,Price.weight p x + t,d.price i + t⟩

local notation "low" => spot (R:=z.hubs) P₀ t (d b) (index d b i₀) y
local notation "top" => spot (R:=R) p (t+depth) Result (u i₀) x

include tr in
theorem stable (i₀ : Wing d b) : r.price (u i₀) = grade d b i₀ :=
  (r.fee _ _ (tr.primary i₀).seen).symm.trans (grade_eq d b i₀).symm

include tr in
theorem fixed_price : (low).arm = (top).arm := by
  change grade d b i₀ + t = r.price (u i₀)-depth + (t+depth)
  rw [stable tr]
  omega

include tr marked unique in
theorem step_order (enc : hit → Visit (input d) (post d) (start d) r.seq
    (pole d b) (ordinal d b) u (grade d b) A₀ B₀ i₀ width) :
    Marks.moves low top width cost hit := by
  obtain ⟨y₀,h⟩ := tr.order B marked x i₀ width enc
  rw [unique.allEq y₀ y] at h
  exact h

include tr saved odd forgetful snd m old acct good marked active unique in
theorem step_charge (event : hit → Price.Touch (grade d b i₀) B₀ (p (R.hub k)+depth) A₀) :
    Marks.paid low top cost hit := by
  have trigger : hit → Price.Touch (grade d b i₀ + t) (B₀+t)
      (p (R.hub k)+(t+depth)) (A₀+t) := by
    intro e
    have w := event e
    unfold Price.Touch at *
    omega
  obtain ⟨y₀,q₀⟩ := Price.charge saved odd forgetful x snd m old acct
    (deck (boxes good)) (Ordered.split (unit d) b) b.prop active marked t trigger
  rw [unique.allEq y₀ y] at q₀
  exact ⟨fixed_price (i₀:=i₀) (t:=t) tr x y,_,q₀⟩

end TF
end NR15.Flag.Ordered
