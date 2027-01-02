import NR15.Tier.TySlots

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle.Veil

open Matrix Finset Skew Skew.Hubs Front Wedge Wedge.Spin Phys Classical
open Phys.Reader Phys.Reader.Collect.ByOwner Branched Branched.Refill
open Ordinary Phase NR53.Repair.Actual.Forest
open Postorder Postorder.Split Contacts.Remap Observed
open Substitute.Pool Phys.Uncut Phys.Uncut.Timeline.Track
open NR15 NR15.Radius
variable {F : Type} [Field F] [DecidableEq F] {r h n m l o j d W : ℕ}
  {T : Selection r}
  {C K G D : Matrix (Fin n) (Fin n) F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)} {g : Fin n → Fin n}
  {z : Cabinet F} {x y : Tableau F} {κ κ' : Replace.Packet F}
  {O : Form F (Fin n → F)}
  {α β γ : Spin.Structure (Fin n)} {π P Q : Fin n → ℤ}
  {side : Fin n → Bool} {Y : FamilyOut F (Fin n)}
  {A A₀ A₁ B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {heads labels : Mem ℕ} {i k : Fin n}
variable [NeZero n] {solver : Sparse.Input F → Sparse.Stage F}
  {issuer : Issuer F} {op : Sparse.Diagonal F}

open NR15.Small.Screen.Dual.Terminal NR15.Small.Screen.Dual.Forecast.Sprint
open NR15.Reel NR15.Log NR15.Shoal
open NR53.Phys.Reader.Collect.Balance

variable {ι : Type*} {δ : ℝ}
  {a₀ b₀ h₀ n₀ t₀ k₀ W₀ : ι → ℕ}
  {T₀ : ι → ℝ}

variable {root f : Fin n → Fin n} {σ π₀ : Fin n → ℤ} {X : Set (Fin n)}
  {mates : Mem ℕ} {b c : Bool}

variable {p₀ : Fin n → ℤ} {L : Set (Fin n)}
  {h₁ : Fin n → Pile F} {μ : Mem Bool}

variable {J : Matrix (Fin n) (Fin n) F} {fees inc : Mem ℤ}

variable {file : Refill.File F} {pin : Fin n → Fin n}
  {G₀ : Fin n → FamilyOut F (Fin n)} {R : ℕ} {Z : Grid F} {out : Rescan.Renew.Raise.Done F}

variable {J₀ : Matrix (Fin n) (Fin n) F}
open Branched.Rescan.Renew

variable {D₀ D₁ : Matrix (Fin n) (Fin n) F} {Y₀ Y₁ : FamilyOut F (Fin n)} {W' : (Fin n → F) →ₗ[F] (Fin n → F)}


open Branched.Rescan.Period
variable {z' : Cabinet F}


variable {K' : Matrix (Fin n) (Fin n) F}

variable {b' : ℕ} {book : Layout b' T n} {τ : Account n}

variable {w : Review.Data F}

variable {ν : Fin n → Prop} {V₁ V₂ : Matrix (Fin n) (Fin n) F}

open Branched.Reduce Branched.Reduce.Peel Branched.Restitch Phys.Bands
variable {I : Type} [Fintype I] {ν₀ : Reprice.Task I n}

open Phys.Reader.Collect.Splitter Postorder.Split.Pages Postorder.Split.Pages.Compressed
variable {L₀ : Roll.Layer F} {U : ℝ}

variable {y₀ : ι → Roll.Layer F} {x₀ : ι → Tableau F}
  {N₀ H₀ D₂ : ι → ℕ} [∀ i, NeZero (n₀ i)]

variable {N H : ℕ}

variable {z₀ : ι → Cabinet F} {u₀ : ι → Mem Bool} {l₀ m₀ : ι → Mem ℕ}
  {f₀ : ι → Mem ℤ} {d₀ : ι → ℕ}

open NR15.Root NR15.Flag Spin.Deferred.Nested

variable {b'' : ℕ} {allBook : Layout b'' (∅ : Selection 0) n}
  {rt f' : Fin n → Fin n}

variable {file' : Refill.File F} {t' : ℕ}

theorem LocalFolio.banded (s : LocalFolio (ledger n d labels out) β X root
      (evalAt n out.1.2) Q B J pin G₀)
    (v : Lot X root f) (u : Catalog X root f book) (l : Even n)
    (w : Dossier n d out β Q B O) (t : Branched.Aligned book β)
    (a : Restitch.Priority (ledger n d labels out) n)
    (e : ∀ i ∈ X, labels i.val = (root i).val) :
    Banded (ledger n d labels out) X pin := by
  obtain ⟨r,f',v',c⟩ := v.enlarge l
  obtain ⟨p,y,q⟩ := v'.catalog
  let m := ledger n d (addressOf r) out
  have pr : Restitch.Priority m n := same_priority (file:=ledger n d labels out) rfl rfl a
  have st := q.restitch v' (file:=m) rfl w.valid (fun i => addressOf_at r i) pr
  obtain ⟨Y,k⟩ := w.ordered (addressOf r)
  obtain ⟨γ,Y',b,h,o,_⟩ := k.orient (legs_of k.kept.taped.built t.zone.subset t.closed)
    (Branched.sign_odd _)
  obtain ⟨g,W,z⟩ := Restitch.complete st o (q.restitch_pairs u c h) (fun _ _ => rfl)
    (w.count.trans b.nodes.symm)
  refine s.grouped (b.zone.trans s.zone) z rfl ?_
  intro i f
  change labels i.val = addressOf r i.val
  rw [e i f,addressOf_at,c _ f]

open NR15.Flag.Glass in
theorem Patched.usage (p : Patched n X z file P pin z')
    (s : LocalFolio file β X root π P B J pin G₀)
    (old : Proper n z) (cnt : file.count ≤ 10*n) (v : Release.Usage n 0 z) :
    Release.Usage n 2 z' := by
  refine ⟨?_,?_⟩
  · intro i
    by_cases h : i ∈ X
    · rw [(p.active i h).2.2]
      have e : Glass.depth file.tape i.val file.count ≤ file.count :=
        (card_filter_le _ _).trans_eq (card_range _)
      have g : (file.pile n file.count i).2.1 ≤ 10*n :=
        (Glass.Slots.book file i.val).size.trans_le (e.trans cnt)
      exact g.trans (Nat.le_add_right _ _)
    rw [(p.other i h).2.2]
    exact (v.depth i).trans (by omega)
  let r (i : Fin n) := ((range file.count).filter fun k => (file.flags k).1 = i.val).card
  have e (i : Fin n) (_ : i ∈ univ) :
      Collect.runsAt (Roll.layer z') i ≤ Collect.runsAt (Roll.layer z) i + r i := by
    change Pile.streaks (piles n z' i) i.val ((Repair.printed z').2.1 i.val) ≤
      Pile.streaks (piles n z i) i.val ((Repair.printed z).2.1 i.val) + r i
    by_cases h : i ∈ X
    · have a := ((s.at_pin (s.inside h).1 (s.inside h).2).live i rfl).head
      refine le_trans ?_ (Nat.le_add_left _ _)
      rw [(p.active i h).1,(p.active i h).2.2,← a]
      exact (Pile.runs_le _ _ _).trans (pivot_slots _ _ _ _ (Glass.Slots.book file i.val))
    rw [(p.other i h).2.2,(p.other i h).1,old]
    exact Nat.le_add_right _ _
  have b : ∑ i, r i ≤ 10*n := (reader_total n file.tape).trans cnt
  refine (Finset.sum_le_sum e).trans ?_
  rw [Finset.sum_add_distrib]
  exact (add_le_add v.runs b).trans (by omega)

end NR53.Repair.Actual.Middle.Veil
