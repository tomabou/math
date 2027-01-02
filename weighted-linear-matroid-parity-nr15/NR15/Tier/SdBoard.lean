import NR15.Tier.ScFacing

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

variable {file : Refill.File F} {pin : Fin n → Fin n}
  {G₀ : Fin n → FamilyOut F (Fin n)} {R : ℕ} {Z : Grid F} {out : Rescan.Renew.Raise.Done F}

variable {J₀ : Matrix (Fin n) (Fin n) F}
open Branched.Rescan.Renew

def Scoped (X : Set (Fin n)) (g : Fin n → Fin n) (C : Matrix (Fin n) (Fin n) F) :=
  ∀ i j, C i j ≠ 0 → i ∈ X ∧ g i = g j

theorem scoped_form (m : Scoped α.zone g C) (k : Keyed α g)
    (e : Built b α π P σ Y A) (r : RawAt α A C) :
    C = physical (form A) := by
  ext i j
  by_cases h : α.together i j
  · exact r i j h
  have u : C i j = 0 := by
    by_contra t
    exact h ((k i (m _ _ t).1 j).mpr (m _ _ t).2)
  rw [u]
  by_cases a : i ∈ α.zone
  · by_cases d : j ∈ α.zone
    · exact (Refill.zero_off e a d h).symm
    symm;by_contra t; exact d ((localized e.confined) _ _ t).2
  exact (e.confined.off a j).symm

def jobOut (solver : Sparse.Input F → Sparse.Stage F) (w : Review.Data F) : Raise.Done F :=
  ((Forest.board w.raw (Review.hot_output solver w).2.2,(Review.hot_output solver w).2.1),
    (Review.hot_output solver w).1)

theorem Service.chart (u : Service solver w book α β P Q A B G D O)
    (e : Supply w book α C P A) (m : Scoped α.zone g C) (k : Keyed α g) :
    physical (forestForm O B) = transport G C ∧
    Flip.Encodes (jobOut solver w).1.1 (transport G C) (rowBits n w.file.rows) := by
  obtain ⟨Y,t⟩ := e.kept
  have b := u.joined.motion
  have c := scoped_form m k t.clean.built e.raw
  refine ⟨?_,Forest.board_correct e.ready.board u.joined.rows e.ready.twin b.gauge⟩
  rw [realized O b.target b.into.one,c,b.raw]

theorem Service.mosaic (u : Service solver w book α β P Q A B G D O)
    (e : Supply w book α C P A) (m : Scoped α.zone g C) (k : Keyed α g)
    (a : w.file.rows ≤ n) :
    Tiled n w.file.rows (jobOut solver w) β Q B ∧
    physical (forestForm O B) = readable n (jobOut solver w).1 := by
  obtain ⟨x,y⟩ := u.chart e m k
  have b := all_axes (x:=(jobOut solver w).1) (κ:=(jobOut solver w).2.1) a
  have h : readable n (jobOut solver w).1 = transport G C :=
    Matrix.ext fun i j => y.read i j
  obtain ⟨Y,z⟩ := u.joined.kept
  have f : Copies n (jobOut solver w).2.1 0
      (clip n w.file.rows (jobOut solver w).1 (jobOut solver w).2.1).archive 0 β.nodes := by
    have t := b.slots
    intro l v
    rw [zero_add]
    have x : l < (orderTag n (jobOut solver w).2.1).count := v.trans_eq u.joined.count.symm
    obtain ⟨j,_,h,_,_⟩ := z.taped.colors (Nat.zero_le l) (by rw [zero_add];exact v)
    refine ⟨x,t.zone _ x,t.time _ x,t.price _ x,?_,funext (t.row _ x)⟩
    exact (t.pin _ x j h).trans h.symm
  refine ⟨⟨a,u.sound,?_,u.joined.count,Y,Copies.keep z f⟩,x.trans h.symm⟩
  rw [h]
  exact b.board y

theorem Service.orders (u : Service solver w book α β P Q A B G D O)
    (e : Supply w book α C P A) (m : Scoped α.zone g C) (k : Keyed α g)
    (a : w.file.rows ≤ n) (labels : Mem ℕ) :
    ∃ Y, Orders (folio n w.file.rows labels (jobOut solver w)) true 0 β
      (finalPrices solver w n) Q (tones n w.file.rows) Y B := by
  obtain ⟨t,c⟩ := u.mosaic e m k a
  let out := jobOut solver w
  let X := clip n w.file.rows out.1 out.2.1
  obtain ⟨Y,y⟩ := t.kept
  have h := (Ordered.read (Y:=X.table) t.board y t.size u.joined.motion.blank c).1
  refine ⟨Y,h.map ?_⟩
  intro l V A _ _ h i b r j d
  have q := t.valid.correct (i:=i.val) (j:=j.val) r j.isLt l
  exact q.trans (h i b r j d)

end NR53.Repair.Actual.Middle.Veil
