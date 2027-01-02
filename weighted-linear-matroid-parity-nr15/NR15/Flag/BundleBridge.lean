import NR15.Flag.BundleFlow

/-! Transport of rank and activation through one physical issue. -/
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

open NR15.Root.Flag
variable {e : Cells d → ℕ} {a : ℕ} {H₀ : Finset (Cells d)}
    {v : Cells d → Cells d → F} {σ : Roster.Sheet F}
    (g : Wires.Honors (input d) (post d) (start d) (order d) H₀ e
      (charcoal d) (wages d) a r.seq σ.2.1 v σ.2.2)
    (set : ∀ i, pole d b i ∈ H₀)


local notation "pos" => locus g set
variable [Nonempty (Wing d b)]
  (l : Linked σ e H₀ r.seq (pole d b) (ordinal d b) (wireKey d b) (locus g set))
  (tone_binary : ∀ i, tones d i = tone (charcoal d i))
  (tint : ∀ i, r.tint i = tone (Wires.palette σ.2.1.1 i.val))
  (price : ∀ i, r.price i = Wires.rates σ.2.1.1 i.val)
local notation "C₀" => Linked.braid l g


variable {n : ℕ} {u : Bool} {M : Mem F} {φ : Dual F (Fin N → F)}
    (bi : Function.Injective e) (lim : ∀ i, e i < n)
    (all : ∀ i ∈ H₀, ∃ j, pole d b j = i)
    (reads : ∀ i, u = false ∨ charcoal d i = true →
      M (e i) = Direct.erase (R.hub k) φ (coords d i))
local notation "Rev₀" => revised g set l tone_binary tint price
local notation "Q₀" => adjustedLedger z k (coords d) r.seq (Revision.cols (Rev₀)) r.tint r.price ls
local notation "job₀" => Bundle.delivery σ n (Prod.fst (h (R.hub k)))
local notation "X₀" => Bundle.issued (job₀)
local notation "st₀" => Bundle.stage (job₀) u

open Bundle
variable {x : Packet} {i₀ j₀ : ℕ} {v₀ : Wing d b}
    (pr : Stores (d b) x) (src : x.1 = σ.1)


include pr src l in
theorem base_leg (t : Linked.wants (charcoal d) e σ.2.1 u (pole d b v₀)) :
    located x u (e (pole d b v₀)) (wireKey d b v₀) := by
  have a := l.inside v₀
  have c : charcoal d (pole d b v₀) = black x (wireKey d b v₀) := by
    unfold charcoal
    have g : tones d (pole d b v₀) = (d b).tint (index d b v₀) := by
      rcases v₀ with ⟨_|_,n⟩
      · exact (n rfl).elim
      rfl
    rw [g,pr.color]
    simp [tone,wireKey]
  refine ⟨?_,?_,?_⟩
  · unfold Bundle.count; rw [src]; exact a
  · unfold wanted; rw [← c]; exact t.2
  unfold name; rw [src]; exact l.names v₀

include l g in
theorem new_leg (t : Linked.wants (charcoal d) e σ.2.1 u (pole d b v₀)) :
    located (X₀) u (e (pole d b v₀)) ((pos) v₀).val := by
  refine ⟨((pos) v₀).isLt.trans_eq g.correct.size.symm,?_,l.reserved g t.1⟩
  change u = false ∨ Wires.palette σ.2.1.1 ((pos) v₀).val = true
  rw [l.point g,l.color_tip g]
  exact t.2

include l g lim all in
theorem carry_back (a₀ : i₀ ∈ pool (X₀) u) (t : i₀ < n) :
    Script.marked (st₀) i₀ := by
  obtain ⟨j,y,c,rfl⟩ := mem_pool.mp a₀
  obtain ⟨v,z,r,w⟩ := l.lower g lim all ⟨j,y.trans_eq g.correct.size⟩ t
  refine (l.active_iff g).mpr ⟨v,⟨z,?_⟩,w⟩
  rw [← l.color_tip g, ← l.point g,r]
  exact c

end TF
end NR15.Flag.Ordered

