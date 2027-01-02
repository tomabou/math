import NR15.Port.Proofs
import NR15.Canopy.Extract
import NR15.Canopy.Trim
import NR15.Mast.Resume
import NR53.RibbonReady
import NR53.QuotaSource
import NR53.FleetCount
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Port


open NR53 NR53.Branched NR53.Branched.UpperFile NR53.Branched.Refill
open NR53.Phys NR53.Wedge Spin Spin.Deferred Spin.Deferred.Nested Wedge.Recover
open NR15.Root.Solo NR15.Root.Pivot NR15.Root.Mid NR53.Phase
open NR15.Tier.Study (span radius)
open NR15.Digit NR15.Flag Finset
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {δ : ℝ}
  {t : Stage F} {x : Digit.Frame F} {X : t.Snapshot} {n p h m d j k b N H : ℕ}

open NR53.Branched.Restart NR53.Postorder NR53.Branched.Reduce.Peel
variable {S : Selection m} {J : Selection p} {w : Fin p → ℤ} {L : Prices m h}
  {e : Reprice.Task (Ordinary.Name p S) n} {i : Fin n} {z : Depot F}
  {y : Tableau F} {v : Addr} {l : Ordinary.Answer} {M : Mat F m p}
  {α β : Spin.Structure (Fin n)} {c : Upper (Fin n)}
  {A B : Form F (Fin n → F)} {s : Fin n → Bool} {π τ χ : Fin n → ℤ}
  {r ρ : Fin n → Fin n} {κ μ : Replace.Packet F}
  {P Q : FamilyOut F (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {C : Matrix (Fin n) (Fin n) F}
  {Y : Restart.Labels} {bits : Mem Bool}
open NR15.Root.Weave NR53.Repair.Actual.Middle.Veil.Release
open NR53.Branched.Restitch NR53.Postorder.Split NR53.Postorder.Split.Pages
open NR53.Postorder.Split.Pages.Compressed
open NR53.Skew

theorem dimension (e : Reprice.Task (Ordinary.Name p S) n) : n = 2*(p+S.card) := by
  have q := Fintype.card_congr e.place
  simp only [Ordinary.Name,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,
    Fintype.card_bool,Fintype.card_coe] at q
  omega

variable {d₀ : Packing.IndexStack F}

def Starting (M : Mat F m p) (w : Fin p → ℤ) (L : Prices m h) (J : Selection p)
    (S : Selection m) (Y : Restart.Labels) (n d : ℕ) (y : Tableau F) (κ : Replace.Packet F) :=
  ∃ _ : NeZero n, ∃ (e : Reprice.Task (Ordinary.Name p S) n) , ∃ τ α P A₀ A,
    Preview M w L J S e d Y y κ τ α P A₀ A

theorem found (g : Branched.Full M w L J S l (z,y,v) d₀) (u : anchored z) (pos : 0 < p) :
    let n := z.1.1.1.1.1
    let d := z.1.1.1.1.2
    let b := normalized z y
    Starting M w L J S (guide n p m z v l) n d b.1 b.2 ∧
      Canopy.Sorted n b.2 ∧ (Bands.rowSet n b.1.1.2.1).card = d ∧ b.2.1 ≤ 10*n ∧
      Reduce.Peel.Trace n (initialArchive z) b.2 := by
  have a := original_color g u
  have len : (normalized z y).2.1 ≤ 10*z.1.1.1.1.1 :=
    (compared _ _ _).trans (g.tenfold u)
  have pad : Padded z.1.1.1.1.1 (normalized z y).2 :=
    (initial_pad z).pack.finish y.2
  obtain ⟨n,e,C,χ,b,r,_,s⟩ := g.shared
  obtain ⟨N,_,_,_,_,_,_,_,_,_,_,o⟩ := g.ready
  have Nn : N = n := o.length.symm.trans b.filed.length
  subst N
  have pn : 0 < n := by rw [dimension e];omega
  let _ := NeZero.mk pn.ne'
  have q : Quotes.Exact z.1.1.1.1.1 (Branched.start z 0) y.2 := g.split
  dsimp only at a ⊢
  rw [b.filed.length] at q pad len a ⊢
  obtain ⟨β,j,_⟩ := b.archive o s q
  have twin : Twin (layout e) (shades n y) := s.axes.symm ▸ s.pair
  have v₀ : Reduced M w L J S (layout e) z.1.1.1.1.2 v l (nowPrice n z)
      (initialArchive z) (normalized z y) := by
    rw [Restart.normalized,b.filed.length]
    exact j.peeled r twin
  obtain ⟨r₀,⟨γ,j₀⟩,wide,trace,_⟩ := v₀
  have org : Organized (leafBits n (normalized z y).1) (initialArchive z) := a.1
  have sorted : Canopy.Sorted n (initialArchive z) :=
    Canopy.collected (z:=unroll z) b.filed.length
  obtain ⟨α,P,A₀,A,h⟩ := in_order j₀ twin
  refine ⟨⟨inferInstance,e,_,_,_,_,_,h,identify b.filed r.names r.mask,⟨_,_,r₀⟩,
    fun i => (Contact.parity b.filed s i).mp,(colors o b.filed g.sparse s).1,?_,
    Coat.trimmed org trace,wide,pad⟩,sorted.trim trace,a.2,len,trace⟩
  obtain ⟨L',xs,d',k⟩ := org
  exact ⟨L',k.filtered d' trace⟩


end NR15.Port
