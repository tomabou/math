import NR15.Tier.SaLease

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
variable {F : Type} [Field F] [DecidableEq F] {r p h n m l o j d W : ℕ}
  {T : Selection r} {book : Layout p T n}
  {C K G D : Matrix (Fin n) (Fin n) F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)} {g : Fin n → Fin n}
  {z : Cabinet F} {x y : Tableau F} {κ κ' : Replace.Packet F}
  {O : Form F (Fin n → F)}
  {α β γ : Spin.Structure (Fin n)} {π P Q : Fin n → ℤ}
  {side : Fin n → Bool} {Y : FamilyOut F (Fin n)}
  {A A₀ A₁ B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {heads labels : Mem ℕ} {i k : Fin n}
variable [NeZero n] {w : Review.Data F} {solver : Sparse.Input F → Sparse.Stage F}
  {issuer : Issuer F} {op : Sparse.Diagonal F}

open NR15.Small.Screen.Dual.Terminal NR15.Small.Screen.Dual.Forecast.Sprint
open NR15.Reel NR15.Log NR15.Shoal
open NR53.Phys.Reader.Collect.Balance

variable {ι : Type*} {δ : ℝ} {u : ι → Review.Data F}
  {a₀ b₀ h₀ n₀ t₀ k₀ W₀ : ι → ℕ}
  {T₀ : ι → ℝ}

variable {root f : Fin n → Fin n} {σ π₀ : Fin n → ℤ} {X : Set (Fin n)}
  {mates : Mem ℕ} {b c : Bool}

variable {a : Fin n → Fin n} {p₀ : Fin n → ℤ} {L : Set (Fin n)}
  {u : Fin n → Fin n → F} {h₁ : Fin n → Pile F} {μ : Mem Bool}

variable {J : Matrix (Fin n) (Fin n) F} {fees inc : Mem ℤ}


def request (n d h : ℕ) (z : Cabinet F) (μ : Mem Bool) (x : Tableau F)
    (labels mates : Mem ℕ) (inc : Mem ℤ) : Review.Data F :=
  let y := stageJob n x (bundle z μ)
  (((emptyPage n d labels x.2 y.refreshed,spansOf x.1.2.1 y),x.1),
    ((Repair.printed z).2.1,mates),inc,h)

structure Manifest (n d : ℕ) (z : Cabinet F) (μ : Mem Bool) (x : Tableau F) [NeZero n] : Prop where
  eco : Economy n x.1.2.1 (stageJob n x (bundle z μ)).1
  good : Pages.ValidInput x.1.2.1 (stageJob n x (bundle z μ)) []
  colors : readColors n x = rowBits n d

structure LotInput (n d h : ℕ) (z : Cabinet F) (μ : Mem Bool) (x : Tableau F)
    (labels mates : Mem ℕ) (inc : Mem ℤ)
    (X : Set (Fin n)) (root f : Fin n → Fin n)
    (J C : Matrix (Fin n) (Fin n) F) : Prop where
  size : (Repair.printed z).1 = (n,d)
  bound : d ≤ n
  proper : Proper n z
  region : Region X root f (currentPin n z)
  marked : Marked X μ
  names : ∀ i ∈ X, labels i.val = (root i).val
  mate : ∀ i ∈ X, mates i.val = (f i).val
  twin : ∀ i ∈ X, tones n d i = tones n d (f i)
  before : ∀ i ∈ X, leafPrice n z i = x.2 i.val
  prices : ∀ i ∈ X, Even (inc i.val + inc (f i).val)
  off : ∀ i ∉ X, x.2 i.val = evalAt n z.1.1.1.2 i ∧ inc i.val = x.2 i.val
  board : Flip.Encodes x.1 C (rowBits n d)
  entries : ∀ i ∈ X, ∀ j ∈ X, currentPin n z i = currentPin n z j → C i j = J i j
  rise : ∀ i : Fin n, x.2 i.val ≤ inc i.val ∧ inc i.val ≤ x.2 i.val + 8
  cap : ∀ i : Fin n, x.2 i.val ≠ inc i.val →
    (Bands.rows (fun k => x.1.2.1 k.val) {j : Fin n | currentPin n z j = currentPin n z i}).card ≤ h

structure Intro (w : Review.Data F) (book : Layout p T n)
    (α : Spin.Structure (Fin n)) (z : Cabinet F) (C : Matrix (Fin n) (Fin n) F)
    (Q : Fin n → ℤ) (A B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F))
    (D : Matrix (Fin n) (Fin n) F) : Prop where
  supply : Supply w book α C Q B
  played : Restitch.Played (orderTag n w.file.tape) α.zone (w.old n)
  stage : Retie.Between (shade n z) (evalAt n z.1.1.1.2) Q (mat A) (mat B) D
  internal : Internal (currentPin n z) D

variable (t : LotInput n d h z μ x labels mates inc X root f J C)
include t

theorem LotInput.colors : shade n z = rowBits n d := by rw [row_bits,t.size]

set_option maxHeartbeats 1400000 in
theorem LotInput.initialize (s : Manifest n d z μ x)
    (a : Extracted z μ X root J M α Y A) :
    ∃ (p : ℕ) (book : Layout p (∅ : Selection 0) n) , ∃ Q B D,
      Catalog X root f book ∧ Intro (request n d h z μ x labels mates inc) book α z C Q A B D := by
  obtain ⟨p,book,u⟩ := t.region.catalog
  have b := u.aligned a.zone a.restricted_real
  have z₀ := u.twin t.twin
  have same : α.uniform (Branched.signs (shade n z)) := by
    rw [t.colors]
    exact Forest.uniform z₀ b.zone.subset b.closed
  obtain ⟨Q,Z,B,D,k,e,raw,off,t₀,int⟩ := a.normalize same t.before
  rw [t.colors] at e
  have y : (Retie.next n (bundle z μ) x.2).1 = α.nodes := a.count
  have data : RawAt α B C := fun i j r =>
    (t.entries _ (a.zone ▸ (Structure.member r).1) _ (a.zone ▸ (Structure.member r).2)
      (a.keyed.local _ _ r)).trans (raw _ _ r)
  let z' := stageJob n x (bundle z μ)
  let : NeZero z'.width := (inferInstance : NeZero n)
  have r := Economy.directory (x:=z') s.eco s.good e y d labels x.2
  have tags : Tags α (Repair.printed z).2.1 := by
    intro i hi j
    rw [t.proper i,t.proper j,Fin.val_inj]
    exact a.keyed _ hi _
  refine ⟨p,book,Q,B,D,u,⟨⟨r,tags,b,y,⟨Q,Z,B,e,data⟩,t.board,z₀,u.names t.names t.mate,
    u.rates t.prices,fun i => (t.rise i).1,?_⟩,⟨Z,e⟩,data,?_⟩,?_,k,int⟩
  · intro i g
    have b : i ∈ α.zone := by
      rw [a.zone]
      exact Classical.by_contradiction (fun q => g (t.off i q).2.symm)
    change (heightSet n (members n (Repair.printed z).2.1 ((Repair.printed z).2.1 i.val)) x.1.2.1).card ≤ h
    rw [cell_members a.keyed tags b]
    exact t.cap _ g
  · intro i hi
    rw [a.zone] at hi
    exact (off i hi).trans ((t.off i hi).1.symm.trans (t.off i hi).2.symm)
  rw [a.zone]
  exact t₀

end NR53.Repair.Actual.Middle.Veil
