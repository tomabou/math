import NR53.DunlinAtlasRebase
import NR53.WideLabLedgerWave
import NR53.WagtailRearmFile
import NR53.WagtailMoveFibre

/-! With a zero-slack upper exchange, both the actual reference cost and the feasibility condition propagate at the compacted dimensions. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Ledger
section
open Matrix Finset Module Skew Crop NR53.Branched Wedge.Recover
open scoped Classical symmDiff
variable {F V : Type} [Field F] [DecidableEq F] [Fintype V] [DecidableEq V]
  {n m t r p h : ℕ} {e : Fin m ↪ Fin n} {f : Fin t ↪ Fin m}
  {S T : Selection r} {J K J₀ J₁ : Selection p}
  {A : Mat F r p} {w : Fin p → ℤ} {L : Prices r h}
  {τ : Reprice.Task (Ordinary.Name p S) m}
  {τ' : Reprice.Task (Ordinary.Name p T) t}
  {D D' : V → Act F n} {c : Upper (Fin m)} {c' : Upper (Fin t)}
  {root ρ φ : Fin m → Fin m} {π χ q q' : Fin m → ℤ}
  {Q Q' : FamilyOut F (Fin m)} {β : Spin.Structure (Fin m)}
  {B₀ B₁ E : Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)}
  {M N H : Form F (Fin m → F)}
  {Z W : List (Fin m)} {y : Ext F (Fin m → F)} {a b : ℤ}
  {G : Ext F (Fin t → F) ≃ₗ[F] Ext F (Fin t → F)}
variable {o : Atlas F V n r p}
variable {ρ₁ φ₁ : Fin t → Fin t} {π₁ χ₁ : Fin t → ℤ} {Q₁ : FamilyOut F (Fin t)}

set_option maxHeartbeats 1300000 in
theorem Atlas.Sound.advance
    (u : o.Sound A w L J τ e D c root ρ π q χ Q B₀ M)
    (r₀ : Upper.Reversal c ρ φ π q χ B₀ M a b y Z W q' Q' B₁ N H)
    (nz : vac (M.C (term F W.reverse * y)) ≠ 0)
    (out : ∀ i ∈ W, i ∉ c.zone)
    (act : Change e o.base D D' H Z) (sub : T ⊆ S)
    (addr : Restart.Maps τ' ((Branched.layout τ).restrict sub) f)
    (fr : UpperFrame f c c') (tr : Tracks f B₁ G)
    (nm : UpperFile.Wave.Named τ' c' φ₁) (lb : Refill.Labels φ₁ ρ₁ c')
    (display : Upper.Display true c' ρ₁ π₁ (q' ∘ f) χ₁ Q₁ G (N.pull (incl F f)))
    (s : Synced (f.trans e) o.base D' c' ρ₁ π₁ χ₁)
    (fees : π₁ = twist (Z++W) π ∘ f)
    (o₁ : ∀ i, χ₁ i % 2 = 1) (un : c'.uniform χ₁)
    (ext : ∀ i ∉ c.zone, q' i = twist W q i)
    (singles : ∀ i, i ∈ W ↔ i ∈ (Branched.layout τ).cuts T)
    (fee : a + weight q W = 0)
    (ref : 2 * cost w J₀ = 2 * cost w J + o.offset D)
    (feas : Feasible A w L J₀ S) :
    ∃ J' J₁, o.Sound A w L J' τ' (f.trans e) D' c' φ₁ ρ₁ π₁ (q' ∘ f) χ₁ Q₁ G
      (N.pull (incl F f)) ∧ 2 * cost w J₁ = 2 * cost w J' + o.offset D' ∧
        Tight A w L J₀ S J₁ T ∧ Feasible A w L J₁ T := by
  obtain ⟨K,v⟩ := u.used r₀.changes r₀.subset out singles
  have j := u.rebase r₀ nz out act sub addr fr tr nm lb display s fees o₁ un ext v
  obtain ⟨J₁,basis,ref₁⟩ := j.basis
  have h := reference_step u.rates ref ref₁ u.synced act s.valid o.nodup
    (by
      have eq : @List.toFinset V (fun a b => Classical.propDecidable (a = b)) =
          @List.toFinset V (inferInstanceAs (DecidableEq V)) :=
        congrArg (@List.toFinset V) (Subsingleton.elim _ _)
      rw [eq,o.total])
    r₀.nodup out v (by rw [r₀.price]; exact fee) (fun i v => u.outside _ (out i v)) sub feas basis
  exact ⟨_,_,j,ref₁,h⟩

end

/-! A completed physical wave updates the lower ledger, the upper representation and a real attainable cost in the same step. -/
section
open NR53.Branched NR53.Branched.UpperFile NR53.Branched.UpperFile.Wave
open Matrix Finset Skew Wedge Spin Spin.Deferred Front
variable {F : Type} [Field F] [DecidableEq F] {α : Addresses}
variable {x : Wave F}
variable {r : Bool} {root ρ ρ' : Fin x.width → Fin x.width}
  {c : Upper (Fin x.width)} {π p q : Fin x.width → ℤ} {s : Fin x.width → Bool}
  {Δ : Set (Fin x.width)} {Z W : List (Fin x.width)} {w b : ℤ}
  {P₀ P₁ : FamilyOut F (Fin x.width)}
  {A C H : Form F (Fin x.width → F)}
  {A₀ A₁ : Ext F (Fin x.width → F) ≃ₗ[F] Ext F (Fin x.width → F)}
  {t y : Ext F (Fin x.width → F)}
open Crop
variable {V : Type} [Fintype V] {n k : ℕ} {B : Base V n} {D : V → Act F n}
  {v : Log F} {e : Fin x.width ↪ Fin n}
  
open Phys Refill Rescan.Period Recovery.Extract
open scoped Classical symmDiff
variable [DecidableEq V] {m d h : ℕ} {S U : Selection d}
  {τ : Reprice.Task (Ordinary.Name m S) x.width}
  {sub : U ⊆ S} {z : Restart.Labels} {root' : Fin x.width → Fin x.width}
  {M : Mem (Pile F)} {D₀ : ℕ} {len : Mem ℕ}
  {o : Atlas F V n d m} {K : Mat F d m} {costs : Fin m → ℤ} {L : Prices d h}
  {J J₀ : Selection m}
  {g : Fin (z.width x.bitAt) ↪ Fin x.width}
  {τ' : Reprice.Task (Ordinary.Name m U) (z.width x.bitAt)}
  {φ : Fin (z.width x.bitAt) → Fin (z.width x.bitAt)}
  {a : Upper (Fin (z.width x.bitAt))} {Q : FamilyOut F (Fin (z.width x.bitAt))}
  {G : Ext F (Fin (z.width x.bitAt) → F) ≃ₗ[F] Ext F (Fin (z.width x.bitAt) → F)}
  {f : Fin (z.width x.bitAt) → Fin (z.width x.bitAt)}
  {T : Fin (z.width x.bitAt) → FamilyOut F (Fin (z.width x.bitAt))}

set_option maxHeartbeats 1500000 in
theorem Atlas.Sound.posted
    (u : o.Sound K costs L J τ e D c root ρ π p (signs s) P₀ A₀ A)
    (entry : Stored v e o.base D k)
    (ref : 2 * cost costs J₀ = 2 * cost costs J + o.offset D)
    (feas : Feasible K costs L J₀ S)
    (idx : Restart.Reindexed τ sub z x.bitAt g τ')
    (hw : W = Rescan.Period.singles (removed (Restart.Units τ) U))
    (out : ∀ i ∈ W, i ∉ c.zone)
    (nz : vac (A.C (term F W.reverse * t)) ≠ 0)
    (fee : w + weight p W = 0)
    (ins : Upper.Installed (x.job.session (Equiv.refl (Fin x.width))) c ρ ρ' π p
      (signs s) A₀ A w b t Z W q P₁ A₁ C H)
    (next : Next x c root' ρ' (twist (Z++W) π) q (switched s (Z++W)) P₁ A₁ C H)
    (outside : ∀ i ∉ c.hidden, root' i = root i)
    (pack : Repacked x (x.updateAt z) c root' (twist (Z++W) π) q
      (switched s (Z++W)) A₁ C g φ a Q G f T) :
    ∃ D' J' J₁, Stored (Ledger.order v (x.updateAt z) x.answer).run (g.trans e) o.base D' (k+1) ∧
      o.Sound K costs L J' τ' (g.trans e) D' a φ φ (leafFees _ (x.packAt (x.updateAt z)).table)
        (q ∘ g) (tones _ (x.packAt (x.updateAt z)).rows) Q G (C.pull (incl F g)) ∧
      2 * cost costs J₁ = 2 * cost costs J' + o.offset D' ∧
      Tight K costs L J₀ S J₁ U ∧ Feasible K costs L J₁ U := by
  obtain ⟨D',store,sync,act⟩ := update_wave entry u.synced ins next pack out
  have names := pack.named (u.names.change u.labels next.labels ins.reversal.changes outside) idx
  have l (i : Fin x.width) : i ∈ W ↔ i ∈ (Branched.layout τ).cuts U := by
    rw [hw,singles_mem,removed_iff,Layout.single]
    rfl
  obtain ⟨J',J₁,r⟩ := u.advance ins.reversal nz out act sub idx.pair pack.print.frame
    pack.print.tracks names pack.print.labels pack.shown sync pack.fees (sign_odd _)
    pack.uniform ins.outside l fee ref feas
  exact ⟨D',J',J₁,store,r⟩

end

end NR53.Wedge.Spin.Deferred.Ledger
