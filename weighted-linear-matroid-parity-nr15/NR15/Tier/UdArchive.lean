import NR15.Tier.UdRecord
import NR15.Flag.GaugePiece
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Forest
open Matrix Finset Skew Wedge Phys Front Classical Branched
open Wedge.Spin Phys.Reader Wedge.Spin.Crop Retie
open Gauge Observed Branched.Refill Phys.Uncut Phys.Uncut.Timeline.Track
open Phys.Reader.Collect.ByOwner
open NR15.Chart NR15.Flag.PairGauge
variable {F : Type} [Field F] [DecidableEq F] {n r p h : ℕ} [NeZero n]
  {A : Mat F r p} {S : Selection r} {L : Prices r h}
  {U : Selection p} {w : Fin p → ℤ} {a : Layout p S n}
  {P init : Fin n → ℤ} {α : Spin.Structure (Fin n)} {κ κ' : Replace.Packet F}
  {solver : Sparse.Input F → Sparse.Stage F} {op : Sparse.Diagonal F}
  {f : ℕ → ℕ} {X₀ : Tableau F} {fees : Mem ℤ} {rows : ℕ}
  {v₀ : Addr} {mask : Ordinary.Answer} {m₀ : NR15.Chart.Marks F}

variable {w' : Fin p → ℤ}
theorem Partitioned.hot_archived
    (g : Partitioned a solver κ (readable n X₀) (fun i => X₀.2 i.val) (shades n X₀)
      init (fun i => fees i.val) κ' op f α 0)
    (issuer : Issuer F) (q : HotSolves solver) (m : Monotone f) (f₀ : f 0 = 0)
    (f₁ : f κ.1 = κ'.1)
    (old : Archived a α P X₀ true κ)
    (h : Branched.Holds A w L U S a rows v₀ mask X₀) (t : Twin a (shades n X₀))
    (rise : ∀ i, X₀.2 i.val ≤ init i) (v : Rates a U w' L init)
    (same : ∀ i ∉ α.zone, X₀.2 i.val = init i ∧ fees i.val = init i ∧
      op i.val = (i.val,1,0)) :
    Branched.Holds A w' L U S a rows v₀ mask (board X₀.1 op,fees) ∧
      (∃ β Q, Archived a β Q (board X₀.1 op,fees) true κ') ∧
      ∀ i : Fin n, |fees i.val - init i| + (spanAt κ' i.val : ℤ) ≤ (spanAt κ i.val : ℤ) := by
  obtain ⟨Y,B,O,k,r,b,j⟩ := old.stored
  have odd := Branched.sign_odd (fun i : Fin n => X₀.1.2.1 i.val)
  have u := rawAt k.taped.built (O:=O) b
  rw [j] at u
  have z := g.hot_record issuer q m k u old.sites.closed odd (fun i _ => rise i)
  rw [offsetSize,zero_add,← old.length,f₁,f₀,Nat.sub_zero] at z
  have y (i) (b : i ∉ α.zone) := (same i b).2.1
  have outside (i) (b : i ∉ α.zone) : P i = fees i.val ∧ op i.val = (i.val,1,0) :=
    ⟨(old.other i b).trans ((same i b).1.trans (y i b).symm),(same i b).2.2⟩
  obtain ⟨β,Q,G,p,d,e⟩ := z.assemble old.sites t odd outside r b j
  obtain ⟨C,side,base,board₀,size⟩ := h.form
  rw [same_board board₀] at e
  have l : Twin a (Branched.signs side) := by
    have c : (fun i : Fin n => X₀.1.2.1 i.val) = side := funext board₀.color
    rw [shades,c] at t;exact t
  have x := board_correct board₀ d l p
  exact ⟨⟨h.names,h.mask,⟨_,_,p.base base,x,size⟩,charged v old.sites z.fees y⟩,
    ⟨β,Q,e.archived x⟩,z.duration_le old.length y⟩

theorem Partitioned.hot_recorded
    (g : Partitioned a solver κ (readable n X₀) (fun i => X₀.2 i.val) (shades n X₀)
      init (fun i => fees i.val) κ' op f α 0)
    (issuer : Issuer F) (q : HotSolves solver) (m : Monotone f) (f₀ : f 0 = 0)
    (f₁ : f κ.1 = κ'.1)
    (old : Archived a α P X₀ true κ)
    (h : Branched.Holds A w L U S a rows v₀ mask X₀) (t : Twin a (shades n X₀))
    (rise : ∀ i, X₀.2 i.val ≤ init i)
    (same : ∀ i ∉ α.zone, X₀.2 i.val = init i ∧ fees i.val = init i ∧
      op i.val = (i.val,1,0))
    (m₁ : Recorded A U a X₀ m₀) :
    Recorded A U a (board X₀.1 op,fees) (updated p v₀ mask.1 op m₀) := by
  obtain ⟨Y,B,O,k,r,b,j⟩ := old.stored
  have odd := Branched.sign_odd (fun i : Fin n => X₀.1.2.1 i.val)
  have u := rawAt k.taped.built (O:=O) b
  rw [j] at u
  have z := g.hot_record issuer q m k u old.sites.closed odd (fun i _ => rise i)
  rw [offsetSize,zero_add,← old.length,f₁,f₀,Nat.sub_zero] at z
  have y (i) (b : i ∉ α.zone) := (same i b).2.1
  have outside (i) (b : i ∉ α.zone) : P i = fees i.val ∧ op i.val = (i.val,1,0) :=
    ⟨(old.other i b).trans ((same i b).1.trans (y i b).symm),(same i b).2.2⟩
  obtain ⟨β,Q,G,p,d,e⟩ := z.assemble old.sites t odd outside r b j
  obtain ⟨C,side,base,board₀,size⟩ := h.form
  rw [same_board board₀] at e
  have l : Twin a (Branched.signs side) := by
    have c : (fun i : Fin n => X₀.1.2.1 i.val) = side := funext board₀.color
    rw [shades,c] at t;exact t
  have x := board_correct board₀ d l p
  have s (i) : G (a.unit i) = axis F (a.unit i) := by
    have out : a.unit i ∉ α.zone := by
      rw [old.sites.zone]
      rintro ⟨j,hj⟩
      exact a.apart _ _ hj
    obtain ⟨w,_,e⟩ := d (a.unit i)
    funext k
    simp [e,(outside _ out).2]
  refine marked m₁ h.names h.mask p s d ?_
  rw [same_board board₀]
  exact same_board x

end NR53.Repair.Actual.Forest


