import NR15.Flag.BundleBridge

/-! Ordering is propagated precisely on the surviving ordinary arms. -/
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


include l g lim all pr src in
theorem belongs : Flow x (X₀) u n (st₀) := by
  refine ⟨l.listed g,?_,?_,fun i => carry_back g set l lim all,?_,?_⟩
  · intro i a
    obtain ⟨v,t,rfl⟩ := (l.active_iff g).mp a
    exact mem_pool.mpr ⟨_,base_leg g set l pr src t⟩
  · intro i a
    obtain ⟨v,t,rfl⟩ := (l.active_iff g).mp a
    exact ⟨mem_pool.mpr ⟨_,new_leg g set l t⟩,lim _⟩
  · intro i j a b t
    obtain ⟨v,p,rfl⟩ := (l.active_iff g).mp a
    obtain ⟨y,q,rfl⟩ := (l.active_iff g).mp b
    exact (l.ahead g v y a b).mpr
      (pr.rise (base_leg g set l pr src p) (base_leg g set l pr src q) t)
  intro i j t
  obtain ⟨p,q,i₁,j₁,pq⟩ := t
  have a := (l.listed g).active i₁
  have b := (l.listed g).active j₁
  obtain ⟨v,m,rfl⟩ := (l.active_iff g).mp a
  obtain ⟨y,o,rfl⟩ := (l.active_iff g).mp b
  refine ⟨_,_,new_leg g set l m,new_leg g set l o,?_⟩
  exact l.rise v y ((l.sorted v y).mpr ((l.ahead g v y a b).mp ⟨p,q,i₁,j₁,pq⟩))

end TF
end NR15.Flag.Ordered

