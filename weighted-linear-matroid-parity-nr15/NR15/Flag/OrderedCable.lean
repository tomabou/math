import NR15.Flag.OrderedPatchWire
import NR15.Flag.OrderedWire
import NR15.Flag.OrderedEvents

/-! The stored positions in the heavy solver log are the genuine
principal positions. Hence the inherited physical indices are in
strict order, before and after replacing the columns. -/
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

def wireKey (d : ↥(TF.Children z k) → Ledger F N L) (b : ↥(TF.Children z k))
    (i : Wing d b) := (index d b i).val

def locus (i : Wing d b) : Fin r.seq.length :=
  ⟨_,g.index _ (set i)⟩

local notation "pos" => locus g set
variable {u : Wing d b → Fin r.seq.length}
  (tr : Transfer d b q own rev ls u)


include tr in
theorem locus_eq : u = pos :=
  funext fun i => (tr.primary i).unique (g.primary _ (set i))

include saved odd forgetful snd m old acct good member diff in
theorem transport (rev : Revision r) (ls : Fin r.seq.length → Finset L) :
    Transfer d b q own rev ls pos := by
  obtain ⟨u,h⟩ := transfer_ledger saved odd forgetful snd m old acct good member diff
    (heavy:=(· ∈ H₀)) set g.priority rev ls
  exact (locus_eq g set h) ▸ h

include saved odd forgetful snd m old acct good member diff in
theorem attach (length : σ.1.1 = (d b).n)
    (names : ∀ i, σ.1.2 (wireKey d b i) = e (pole d b i)) :
    Linked σ e H₀ r.seq (pole d b) (ordinal d b) (wireKey d b) pos := by
  have t := transport saved odd forgetful snd m old acct good member diff g set (keep r) (fun _ => ∅)
  refine ⟨set,fun i => (index d b i).isLt.trans_eq length.symm,?_,?_,
    fun i j => wing_lt d b i j,names,t.primary,t.follows⟩
  · intro i u
    exact ⟨pick d b ⟨i,u.trans_eq length⟩,rfl⟩
  intro i j u
  exact (pick_index d b i).symm.trans ((congrArg (pick d b) (Fin.ext u)).trans (pick_index d b j))

end TF
end NR15.Flag.Ordered
